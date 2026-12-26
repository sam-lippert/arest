import LambdaHost.Core.GuardEvents
import LambdaHost.Core.DefaultForms
import LambdaHost.Admissibility

/-! # The live step of a machine (AREST, Proposition 2)

A trigger is applied when a write states it, and the current Status is a stored fact. A write moves an instance from the
Status it holds by the triggers the write states, in the order of the machine's Transitions (ordered), and then by those
that rules give (Motion.model): each takes the first Transition that leaves that Status, is triggered by the fact type
and has every guard met. Where that is the end of a machine nested in this one, the same trigger takes it on by the
first that leaves it, as often as machines are nested.
A trigger that finds none moves nothing, then or later, unless it is stated again. So a write reads the Statuses of the
instances its triggers name and no history of theirs.

The form folds the triggers of an instance from the last to the first (Backus's insert, 11.2.4) over a table: for each
Status of the machine, where the triggers folded so far leave an instance that stands in it. The row of the Status it
holds is the answer (moveF_correct), and that is the paper's live machine over its triggers (run_live). -/

namespace Core.Serve

/-- A Transition as a machine takes it: its name, its source and target Status, its trigger's fact type and the
position, counted from 1, of the role the machine's object type plays in that fact type. -/
structure Step where
  tr : String
  src : String
  dst : String
  k : String
  pos : Nat
deriving BEq, Repr

/-- A machine: the object type it is for, the Status its instances start in, its Transitions in the machine's order, and
the Statuses that end a machine nested in it. -/
structure Machine where
  ty : String
  start : String
  steps : List Step
  ends : List String := []
deriving Repr

def eventKeys (ms : List Machine) := (ms.flatMap fun m => m.steps.map (·.k)).eraseDups

end Core.Serve

namespace Core.Serve.Moves
open Guard

private theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      find_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem foldl_congr' {α β : Type} {f g : β → α → β} :
    ∀ {l : List α} (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a List.mem_cons_self,
      foldl_congr' _ fun b a ha => h b a (List.mem_cons_of_mem _ ha)]

private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem evF_cond_tv {p f g : Form} {x : Obj} {b : Bool} (h : evF p x = some (tv b)) :
    evF (.cond p f g) x = if b then evF f x else evF g x := by
  cases b with
  | true => rw [evF_cond_T _ _ _ _ h]; rfl
  | false => rw [evF_cond_F _ _ _ _ h]; rfl

/-! ## What the triggers do -/

/-- The Status some triggers leave an instance in that stands in s, and the Transitions it passes, in order. Each
trigger is what it may do: the steps it triggers whose guards are met. -/
def run : List (List Step) → String → String × List String
  | [], s => (s, [])
  | a :: es, s => match a.find? (·.src == s) with
    | some t => ((run es t.dst).1, t.tr :: (run es t.dst).2)
    | none => run es s

/-- The steps a trigger takes after the last ones: those out of a Status that ends a nested machine, which one of the
last leads to. There are as many as machines are nested in one another. -/
def onward (m : Machine) (mine : List Step) : Nat → List Step → List (List Step)
  | 0, _ => []
  | n + 1, last =>
    let next := mine.filter fun st => m.ends.contains st.src && last.any (·.dst == st.src)
    if next.isEmpty then [] else next :: onward m mine n next

/-- The steps a fact of a fact type triggers, one list for each step it takes an instance. -/
def passes (m : Machine) (k : String) : List (List Step) :=
  let mine := m.steps.filter (·.k == k)
  mine :: onward m mine m.steps.length mine

private theorem onward_mem {m : Machine} {mine : List Step} : ∀ {n : Nat} {last sts : List Step},
    sts ∈ onward m mine n last → ∀ st ∈ sts, st ∈ mine
  | 0, _, _, h => by cases h
  | n + 1, last, sts, h => by
    unfold onward at h
    dsimp only at h
    split at h
    · cases h
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun st hs => (List.mem_filter.mp hs).1
      · exact onward_mem h

theorem passes_mem {m : Machine} {k : String} {sts : List Step} (h : sts ∈ passes m k) :
    ∀ st ∈ sts, st ∈ m.steps ∧ st.k = k := by
  intro st hs
  have : st ∈ m.steps.filter (·.k == k) := by
    rcases List.mem_cons.mp h with rfl | h
    · exact hs
    · exact onward_mem h st hs
  simpa using this

/-- Where no machine is nested, a trigger takes one step. -/
theorem passes_flat {m : Machine} (flat : m.ends = []) (k : String) : passes m k = [m.steps.filter (·.k == k)] := by
  have : ∀ (n : Nat) (mine last : List Step), onward m mine n last = [] := by
    intro n mine last
    cases n with
    | zero => rfl
    | succ n => simp [onward, flat]
  rw [passes, this]

/-- Of some steps, those whose guards a trigger meets over the population. -/
def meets (P : List Fact) (e : Fact) (sts : List Step) : List Step := sts.filter fun st => permits P st.tr e

/-- What a trigger may do: the steps it triggers, each guard met over the population, for each step it takes. -/
def altsOf (P : List Fact) (m : Machine) (e : Fact) : List (List Step) := (passes m e.1).map (meets P e)

/-- The paper's schema over some Transitions, each by the fact type that triggers it. -/
def schemaOf (sts : List Step) : Admissibility.Schema :=
  { transitions := sts.map fun st => ⟨st.k, st.src, st.dst⟩, declaresUser := false }

/-- Each step a trigger takes is one step of the paper's machine, over the Transitions whose guards the population
meets. -/
theorem step_alts {P : List Fact} {m : Machine} {e : Fact} {sts : List Step} (h : sts ∈ altsOf P m e) (τ : Nat)
    (s : String) :
    Admissibility.step (schemaOf sts) s ⟨τ, e.1⟩ = ((sts.find? (·.src == s)).map (·.dst)).getD s := by
  obtain ⟨ps, hp, rfl⟩ := List.mem_map.mp h
  have hk : ∀ st ∈ meets P e ps, st.k = e.1 := fun st hs => (passes_mem hp st (List.mem_filter.mp hs).1).2
  have h : ((schemaOf (meets P e ps)).transitions.find? fun t => t.label == e.1 && t.source == s) =
      ((meets P e ps).find? (·.src == s)).map fun st => ⟨st.k, st.src, st.dst⟩ := by
    simp only [schemaOf, List.find?_map, Function.comp_def]
    congr 1
    apply find_congr
    intro st hs
    simp [hk st hs]
  rw [Admissibility.step, h]
  cases (meets P e ps).find? (·.src == s) <;> rfl

private theorem run_append : ∀ (a b : List (List Step)) (s : String), (run (a ++ b) s).1 = (run b (run a s).1).1
  | [], _, _ => rfl
  | x :: a, b, s => by
    rw [List.cons_append, run, run]
    cases x.find? (·.src == s) with
    | none => exact run_append a b s
    | some t => exact run_append a b t.dst

private theorem run_steps {P : List Fact} {m : Machine} {e : Fact} (τ : Nat) : ∀ {es : List (List Step)},
    (∀ sts ∈ es, sts ∈ altsOf P m e) → ∀ s : String,
      (run es s).1 = es.foldl (fun s sts => Admissibility.step (schemaOf sts) s ⟨τ, e.1⟩) s
  | [], _, _ => rfl
  | x :: es, h, s => by
    have ih := @run_steps P m e τ es fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, step_alts (h x List.mem_cons_self), run]
    cases x.find? (·.src == s) with
    | none => exact ih s
    | some t => exact ih t.dst

/-- The Status the triggers leave is the paper's live machine's: for each, in the order they arrive, a step, and one
more wherever the last led to the end of a nested machine. -/
theorem run_live (P : List Fact) (m : Machine) (τ : Fact → Nat) (E : List Fact) (s : String) :
    (run (E.flatMap (altsOf P m)) s).1 = E.foldl (fun s e =>
      (altsOf P m e).foldl (fun s sts => Admissibility.step (schemaOf sts) s ⟨τ e, e.1⟩) s) s := by
  induction E generalizing s with
  | nil => rfl
  | cons e E ih => rw [List.flatMap_cons, run_append, List.foldl_cons, ih, run_steps (τ e) fun _ h => h]

/-- Where no machine is nested and every guard is met, it is one machine for all of them (Admissibility.live). -/
theorem run_ungated (P : List Fact) (m : Machine) (τ : Fact → Nat) (E : List Fact) (s : String) (flat : m.ends = [])
    (h : ∀ e ∈ E, ∀ st ∈ m.steps, permits P st.tr e = true) :
    (run (E.flatMap (altsOf P m)) s).1 = Admissibility.live (schemaOf m.steps) s (E.map fun e => ⟨τ e, e.1⟩) := by
  rw [run_live P m τ, Admissibility.live_eq_foldl, List.foldl_map]
  apply foldl_congr'
  intro a e he
  have all : meets P e (m.steps.filter (·.k == e.1)) = m.steps.filter (·.k == e.1) :=
    List.filter_eq_self.mpr fun st hs => h e he st (List.mem_filter.mp hs).1
  rw [altsOf, passes_flat flat, List.map_singleton, all, List.foldl_cons, List.foldl_nil]
  have : ((schemaOf (m.steps.filter (·.k == e.1))).transitions.find? fun t => t.label == e.1 && t.source == a) =
      (schemaOf m.steps).transitions.find? fun t => t.label == e.1 && t.source == a := by
    simp only [schemaOf, List.find?_map, List.find?_filter, Function.comp_def]
    congr 1
    apply find_congr
    intro st _
    cases st.k == e.1 <;> rfl
  rw [Admissibility.step, Admissibility.step, this]

/-! ## Rows by their first value -/

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def each (f xs : Form) := Form.comp (.alpha f) xs
private def nilF := Form.const (.q [])
private def keyedF (xs : Form) := bin "theta:keyed" (.const (.n 1)) xs

theorem keyed_map {α : Type} (L : List α) (g : α → Obj) (key : α → String)
    (hg : ∀ d, ∃ rest, g d = .q (.a (key d) :: rest)) (hn : L.length < 2 ^ 62) :
    ∃ ix, prim "theta:keyed" (.q [.n 1, .q (L.map g)]) = some ix ∧ ∀ k,
      prim "theta:at_key" (.q [.a k, ix]) = some (.q ((L.filter (key · == k)).map g)) ∧
      prim "theta:has_key" (.q [.a k, ix]) = some (tv (L.any (key · == k))) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map g)
    (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; obtain ⟨rest, h⟩ := hg d; exact ⟨_, _, h⟩)
    (by simpa using hn)
  have hh : ∀ d k, Obj.beq (Keyed.headO (g d)) (.a k) = (key d == k) := by
    intro d k
    obtain ⟨rest, h⟩ := hg d
    rw [h]
    exact beq_atoms _ _
  refine ⟨ix, by rw [Agg.prim_keyedP]; exact hix, fun k => ?_⟩
  rw [JoinForm.prim_atKey, JoinForm.prim_hasKey, (hk (.a k)).1, (hk (.a k)).2, List.filter_map, List.any_map]
  constructor
  · rw [show ((fun r => (Keyed.headO r).beq (.a k)) ∘ g) = (key · == k) from funext fun d => hh d k]
  · rw [show ((fun r => (Keyed.headO r).beq (.a k)) ∘ g) = (key · == k) from funext fun d => hh d k]

/-- Over ⟨key, rows⟩: the rows whose first value is the key, for rows as few as a machine's Statuses. -/
private def atF : Form :=
  .comp (each (.sel 2) (.filter (bin "eq" (.sel 1) (.comp (.sel 1) (.sel 2))))) (.prim "distl")

private theorem atF_map {α : Type} (L : List α) (g : α → Obj) (key : α → String)
    (hg : ∀ d, ∃ rest, g d = .q (.a (key d) :: rest)) (k : String) :
    evF atF (.q [.a k, .q (L.map g)]) = some (.q ((L.filter (key · == k)).map g)) := by
  have ht : ∀ d, evF (bin "eq" (.sel 1) (.comp (.sel 1) (.sel 2))) (.q [.a k, g d]) = some (tv (key d == k)) := by
    intro d
    obtain ⟨rest, h⟩ := hg d
    rw [h]
    change prim "eq" (.q [.a k, .a (key d)]) = _
    rw [prim_eq, beq_atoms, Bool.beq_comm]
  rw [atF, evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map, each, evF_comp, evF_filter _ _ (by
    intro y hy
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    rw [Function.comp_apply, ht]
    rfl), Option.bind_some, List.filter_map, evF_alpha,
    mapM_map_some (evF (.sel 2)) ((fun z => Obj.q [.a k, z]) ∘ g) g _ (fun _ _ => rfl), Option.map_some]
  congr 4
  funext d
  simp only [Function.comp_apply, ht, holds_tv]

/-! ## One instance -/

def altObj (st : Step) : Obj := .q [.a st.src, .a st.dst, .a st.tr]
def altsObj (a : List Step) : Obj := .q (a.map altObj)

/-- A Status of the table, where the triggers leave an instance that stands in it, and the Transitions passed. -/
def rowObj (es : List (List Step)) (s : String) : Obj := .q [.a s, .a (run es s).1, atoms (run es s).2]
def tableObj (ss : List String) (es : List (List Step)) : Obj := .q (ss.map (rowObj es))

/-- Over ⟨row, table, what the trigger may do from the row's Status⟩, where that is something: the row a trigger
earlier. -/
private def takenF : Form :=
  let hit := Form.comp (.sel 1) (.sel 3)
  .comp (listF [.sel 1, .comp (.sel 2) (.sel 3), bin "apndl" (.comp (.sel 3) (.sel 2)) (.comp (.sel 3) (.sel 3))])
    (listF [.comp (.sel 1) (.sel 1), hit, .comp (.sel 1) (.comp atF (.pair (.comp (.sel 2) hit) (.sel 2)))])

/-- Over ⟨⟨what a trigger may do, table⟩, row⟩: the row a trigger earlier. -/
private def rowF : Form :=
  let hits := Form.comp atF (.pair (.comp (.sel 1) (.sel 2)) (.comp (.sel 1) (.sel 1)))
  .comp (.cond (op "null" (.sel 3)) (.sel 1) takenF) (listF [.sel 2, .comp (.sel 2) (.sel 1), hits])

/-- Over ⟨what a trigger may do, table⟩: the table a trigger earlier. -/
def stepF : Form := each rowF (bin "distl" (.prim "id") (.sel 2))

private theorem rowF_correct (ss : List String) (es : List (List Step)) (a : List Step) (s : String)
    (hd : ∀ t ∈ a, t.dst ∈ ss) :
    evF rowF (.q [.q [altsObj a, tableObj ss es], rowObj es s]) = some (rowObj (a :: es) s) := by
  have hh : evF (.comp atF (.pair (.comp (.sel 1) (.sel 2)) (.comp (.sel 1) (.sel 1))))
      (.q [.q [altsObj a, tableObj ss es], rowObj es s]) = some (altsObj (a.filter (·.src == s))) :=
    atF_map a altObj (·.src) (fun _ => ⟨_, rfl⟩) s
  have hp : evF (listF [.sel 2, .comp (.sel 2) (.sel 1),
        .comp atF (.pair (.comp (.sel 1) (.sel 2)) (.comp (.sel 1) (.sel 1)))])
      (.q [.q [altsObj a, tableObj ss es], rowObj es s]) =
      some (.q [rowObj es s, tableObj ss es, altsObj (a.filter (·.src == s))]) := by
    simp only [evF_listF, List.mapM_cons, List.mapM_nil, hh]
    rfl
  rw [rowF, evF_comp, hp, Option.bind_some]
  have hf := List.head?_filter (p := fun t : Step => t.src == s) (l := a)
  cases hc : a.filter (·.src == s) with
  | nil =>
    rw [hc] at hf
    rw [evF_cond_T _ _ _ _ (by rfl)]
    have : run (a :: es) s = run es s := by rw [run, ← hf]; rfl
    simp only [rowObj, this]
    rfl
  | cons t rest =>
    rw [hc] at hf
    have ht : t ∈ a := (List.mem_filter.mp (hc ▸ List.mem_cons_self)).1
    rw [evF_cond_F _ _ _ _ (by rfl)]
    have hat : evF (.comp (.sel 1) (.comp atF (.pair (.comp (.sel 2) (.comp (.sel 1) (.sel 3))) (.sel 2))))
        (.q [rowObj es s, tableObj ss es, altsObj (t :: rest)]) = some (rowObj es t.dst) := by
      have := atF_map ss (rowObj es) id (fun _ => ⟨_, rfl⟩) t.dst
      rw [evF_comp, evF_comp, show evF (.pair (.comp (.sel 2) (.comp (.sel 1) (.sel 3))) (.sel 2))
        (.q [rowObj es s, tableObj ss es, altsObj (t :: rest)]) = some (.q [.a t.dst, tableObj ss es]) from rfl,
        Option.bind_some, tableObj, this, Option.bind_some]
      obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨hd t ht, by simp⟩ : t.dst ∈ ss.filter (id · == t.dst)))
      have : r = t.dst := by
        have := (List.mem_filter.mp (hr ▸ List.mem_cons_self : r ∈ ss.filter (id · == t.dst))).2
        simpa using this
      rw [hr, this]
      rfl
    have hq : evF (listF [.comp (.sel 1) (.sel 1), .comp (.sel 1) (.sel 3),
          .comp (.sel 1) (.comp atF (.pair (.comp (.sel 2) (.comp (.sel 1) (.sel 3))) (.sel 2)))])
        (.q [rowObj es s, tableObj ss es, altsObj (t :: rest)]) = some (.q [.a s, altObj t, rowObj es t.dst]) := by
      simp only [evF_listF, List.mapM_cons, List.mapM_nil, hat]
      rfl
    rw [takenF, evF_comp, hq, Option.bind_some]
    have : run (a :: es) s = ((run es t.dst).1, t.tr :: (run es t.dst).2) := by rw [run, ← hf]; rfl
    simp only [rowObj, this]
    rfl

theorem stepF_correct (ss : List String) (es : List (List Step)) (a : List Step) (hd : ∀ t ∈ a, t.dst ∈ ss) :
    evF stepF (.q [altsObj a, tableObj ss es]) = some (tableObj ss (a :: es)) := by
  have h0 : evF (bin "distl" (.prim "id") (.sel 2)) (.q [altsObj a, tableObj ss es]) =
      some (.q ((ss.map (rowObj es)).map fun r => .q [.q [altsObj a, tableObj ss es], r])) := by
    change prim "distl" (.q [.q [altsObj a, tableObj ss es], .q (ss.map (rowObj es))]) = _
    rw [prim_distl]
  rw [stepF, each, evF_comp, h0, Option.bind_some, List.map_map, evF_alpha,
    mapM_map_some (evF rowF) ((fun r => Obj.q [.q [altsObj a, tableObj ss es], r]) ∘ rowObj es) (rowObj (a :: es)) ss
      (fun s _ => rowF_correct ss es a s hd)]
  rfl

theorem insO_cons (g : Obj → Option Obj) (x : Obj) {l : List Obj} (h : l ≠ []) :
    insO g (x :: l) = (insO g l).bind fun acc => g (.q [x, acc]) := by
  cases l with
  | nil => exact absurd rfl h
  | cons y l => rfl

/-- Over an instance's triggers in order, each as what it may do: the machine's table. -/
def tableF (ss : List String) : Form :=
  .comp (.insert stepF) (bin "concat" (.prim "id") (.const (.q [tableObj ss []])))

theorem tableF_correct (ss : List String) (es : List (List Step)) (hd : ∀ a ∈ es, ∀ t ∈ a, t.dst ∈ ss) :
    evF (tableF ss) (.q (es.map altsObj)) = some (tableObj ss es) := by
  have h0 : evF (bin "concat" (.prim "id") (.const (.q [tableObj ss []]))) (.q (es.map altsObj)) =
      some (.q (es.map altsObj ++ [tableObj ss []])) := by
    change (evF (.pair (.prim "id") (.const (.q [tableObj ss []]))) (.q (es.map altsObj))).bind _ = _
    rw [evF_pair, evF_prim, prim_id, Option.bind_some, evF_const, Option.bind_some, Option.bind_some, evF_prim,
      prim_concat2]
  rw [tableF, evF_comp, h0, Option.bind_some]
  change insO (evF stepF) _ = _
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ih := ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))
      (by
        change (evF (.pair (.prim "id") (.const (.q [tableObj ss []]))) (.q (es.map altsObj))).bind _ = _
        rw [evF_pair, evF_prim, prim_id, Option.bind_some, evF_const, Option.bind_some, Option.bind_some, evF_prim,
          prim_concat2])
    rw [List.map_cons, List.cons_append, insO_cons _ _ (by simp), ih, Option.bind_some]
    exact stepF_correct ss es a (hd a List.mem_cons_self)

/-- Over ⟨the Status an instance holds, its triggers⟩: that Status's row. -/
def finalF (ss : List String) : Form := .comp (.sel 1) (.comp atF (.pair (.sel 1) (.comp (tableF ss) (.sel 2))))

theorem finalF_correct (ss : List String) (es : List (List Step)) (s : String) (hs : s ∈ ss)
    (hd : ∀ a ∈ es, ∀ t ∈ a, t.dst ∈ ss) :
    evF (finalF ss) (.q [.a s, .q (es.map altsObj)]) = some (rowObj es s) := by
  have h0 : evF (.pair (.sel 1) (.comp (tableF ss) (.sel 2))) (.q [.a s, .q (es.map altsObj)]) =
      some (.q [.a s, tableObj ss es]) := by
    rw [evF_pair, evF_comp]
    change (some (Obj.a s)).bind (fun u => ((some (Obj.q (es.map altsObj))).bind (evF (tableF ss))).bind _) = _
    rw [Option.bind_some, Option.bind_some, tableF_correct ss es hd]
    rfl
  rw [finalF, evF_comp, evF_comp, h0, Option.bind_some, tableObj, atF_map ss (rowObj es) id (fun _ => ⟨_, rfl⟩) s,
    Option.bind_some]
  obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨hs, by simp⟩ : s ∈ ss.filter (id · == s)))
  have : r = s := by
    have := (List.mem_filter.mp (hr ▸ List.mem_cons_self : r ∈ ss.filter (id · == s))).2
    simpa using this
  rw [hr, this]
  rfl

/-! ## A machine -/

/-- The Statuses an instance of the machine can stand in. -/
def statuses (m : Machine) : List String := ddS (m.start :: m.steps.flatMap fun st => [st.src, st.dst])

/-- The fact types that trigger the machine, and the role each names its instance in. -/
def kinds (m : Machine) : List String := ddS (m.steps.map (·.k))
def posOf (m : Machine) (k : String) : Nat := ((m.steps.find? (·.k == k)).map (·.pos)).getD 1

/-- A trigger as the machine takes it: the instance it names beside what it may do, for each step it takes. -/
def rowsOf (P : List Fact) (m : Machine) (e : Fact) : List (String × List Step) :=
  if e.1 ∈ kinds m then (e.2[posOf m e.1 - 1]?).toList.flatMap fun x => (altsOf P m e).map (x, ·) else []

/-- Each fact of a fact type that relates two values, as the pair. -/
def pairs (P : List Fact) (k : String) : List (String × String) :=
  (sliceOf P k).filterMap fun f => match f.2 with | [a, b] => some (a, b) | _ => none

/-- The Status the population holds of an instance, one of the machine's, and where it holds none the initial one. -/
def statusOf (P : List Fact) (cur : String) (m : Machine) (x : String) : String :=
  ((((pairs P cur).filter fun p => (statuses m).contains p.2 && p.1 == x).head?).map (·.2)).getD m.start

/-- The instances of the machine that some triggers move: each with the Status it held, the one it stands in now and
the Transitions it passed. -/
def moved (ik cur : String) (P : List Fact) (m : Machine) (E : List Fact) :
    List (String × String × String × List String) :=
  let rows := E.flatMap (rowsOf P m)
  (((ddS (rows.map (·.1))).filter fun x => (pairs P ik).contains (x, m.ty)).map fun x =>
    let s := statusOf P cur m x
    (x, s, run ((rows.filter (·.1 == x)).map (·.2)) s)).filter fun r => !r.2.2.2.isEmpty

/-- What the triggers of a write need of its facts: each names an instance, and what tells an instance's types and
Status relates two values. -/
structure Fits (ik cur : String) (P : List Fact) (m : Machine) (E : List Fact) : Prop where
  names : ∀ e ∈ E, e.1 ∈ kinds m → 0 < posOf m e.1 ∧ posOf m e.1 ≤ e.2.length
  types : ∀ f ∈ P, f.1 = ik → f.2.length = 2
  holds : ∀ f ∈ P, f.1 = cur → f.2.length = 2
  few : P.length < 2 ^ 62 ∧ (E.flatMap (rowsOf P m)).length < 2 ^ 62

/-- Over ⟨the facts by fact type, a trigger⟩: a step it triggers, where every guard is met. -/
private def altF (st : Step) : Form :=
  .cond (op "null" (.comp (permittedF st.tr) (.pair (.sel 1) (listF [.sel 2])))) nilF (.const (.q [altObj st]))

private def altsF (sts : List Step) : Form := catF (sts.map altF)

/-- Over ⟨the facts by fact type, a trigger⟩: it as the machine takes it, a row for each step, none for a fact type
that triggers nothing of the machine. -/
def triggerF (m : Machine) : Form :=
  (kinds m).foldr (fun k rest => .cond (bin "eq" (.comp (.sel 1) (.sel 2)) (.const (.a k)))
    (listF ((passes m k).map fun sts => .pair (.comp (.sel (posOf m k + 1)) (.sel 2)) (altsF sts))) rest) nilF

private def entObj (r : String × List Step) : Obj := .q [.a r.1, altsObj r.2]

theorem cat_map {α : Type} (x : Obj) (g : α → Form) (r : α → List Obj) :
    ∀ L : List α, (∀ a ∈ L, evF (g a) x = some (.q (r a))) → evF (catF (L.map g)) x = some (.q (L.flatMap r))
  | [], _ => rfl
  | a :: L, h => by
    rw [List.map_cons, catF, evF_comp, evF_pair, h a (by simp), Option.bind_some,
      cat_map x g r L (fun b hb => h b (by simp [hb])), Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [List.flatMap_cons]

private theorem altF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (st : Step) (e : Fact) :
    evF (altF st) (.q [ix, e.obj]) = some (.q (if permits P st.tr e then [altObj st] else [])) := by
  have hp : evF (.comp (permittedF st.tr) (.pair (.sel 1) (listF [.sel 2]))) (.q [ix, e.obj]) =
      some (popObj ([e].filter (permits P st.tr))) := by
    rw [evF_comp, show evF (.pair (.sel 1) (listF [.sel 2])) (.q [ix, e.obj]) = some (.q [ix, popObj [e]]) from rfl,
      Option.bind_some, permittedF_correct hi]
  have hn : evF (op "null" (.comp (permittedF st.tr) (.pair (.sel 1) (listF [.sel 2])))) (.q [ix, e.obj]) =
      some (tv !(permits P st.tr e)) := by
    rw [op, evF_comp, hp, Option.bind_some, evF_prim, popObj, prim_null]
    cases h : permits P st.tr e <;> simp [h]
  rw [altF, evF_cond_tv hn]
  cases permits P st.tr e <;> rfl

private theorem altsF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (e : Fact) (sts : List Step) :
    evF (altsF sts) (.q [ix, e.obj]) = some (altsObj (meets P e sts)) := by
  rw [altsF, cat_map _ altF (fun st => if permits P st.tr e then [altObj st] else []) _
    (fun st _ => altF_correct hi st e), altsObj, meets]
  congr 2
  induction sts with
  | nil => rfl
  | cons st sts ih =>
    cases hp : permits P st.tr e <;>
      simp only [List.filter_cons, hp, ite_true, Bool.false_eq_true, ite_false, List.flatMap_cons, List.map_cons,
        List.nil_append, List.singleton_append, ih]

private theorem triggerF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (m : Machine) (e : Fact)
    (hn : e.1 ∈ kinds m → 0 < posOf m e.1 ∧ posOf m e.1 ≤ e.2.length) :
    evF (triggerF m) (.q [ix, e.obj]) = some (.q ((rowsOf P m e).map entObj)) := by
  suffices ∀ ks : List String, (∀ k ∈ ks, k ∈ kinds m) →
      evF (ks.foldr (fun k rest => .cond (bin "eq" (.comp (.sel 1) (.sel 2)) (.const (.a k)))
        (listF ((passes m k).map fun sts => .pair (.comp (.sel (posOf m k + 1)) (.sel 2)) (altsF sts))) rest) nilF)
        (.q [ix, e.obj]) = some (.q ((if e.1 ∈ ks then (e.2[posOf m e.1 - 1]?).toList.flatMap fun x =>
          (altsOf P m e).map (x, ·) else []).map entObj)) from
    this (kinds m) (fun _ h => h)
  intro ks
  induction ks with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro hks
    have ht : evF (bin "eq" (.comp (.sel 1) (.sel 2)) (.const (.a k))) (.q [ix, e.obj]) = some (tv (e.1 == k)) := by
      change prim "eq" (.q [.a e.1, .a k]) = _
      rw [prim_eq, beq_atoms]
    rw [List.foldr_cons, evF_cond_tv ht]
    by_cases hk : e.1 = k
    · subst hk
      obtain ⟨h0, h1⟩ := hn (hks _ List.mem_cons_self)
      have hx : e.2[posOf m e.1 - 1]? = some (e.2[posOf m e.1 - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hs : evF (.comp (.sel (posOf m e.1 + 1)) (.sel 2)) (.q [ix, e.obj]) =
          some (.a (e.2[posOf m e.1 - 1]'(by omega))) := by
        change evF (.sel (posOf m e.1 + 1)) (.q (.a e.1 :: e.2.map .a)) = _
        rw [evF_sel, Nat.add_sub_cancel]
        obtain ⟨p, hp⟩ : ∃ p, posOf m e.1 = p + 1 := ⟨posOf m e.1 - 1, by omega⟩
        simp only [hp, List.getElem?_cons_succ, List.getElem?_map, Nat.add_sub_cancel]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, hx, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [evF_listF, mapM_map_some _ _ (fun sts => entObj (e.2[posOf m e.1 - 1]'(by omega), meets P e sts)) _
        (fun sts _ => by simp only [evF_pair, hs, altsF_correct hi e, Option.bind_some, entObj]), Option.map_some,
        altsOf, List.map_map, List.map_map]
      rfl
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ite_false, List.mem_cons, hk, false_or]
      exact ih fun j hj => hks j (List.mem_cons_of_mem _ hj)

/-- Over ⟨the facts by fact type, triggers in order⟩: each the machine takes. -/
def triggersF (m : Machine) : Form := op "concat" (each (triggerF m) (bin "distl" (.sel 1) (.sel 2)))

theorem triggersF_correct {P E : List Fact} {ix : Obj} (hi : Indexed ix P) (m : Machine)
    (hn : ∀ e ∈ E, e.1 ∈ kinds m → 0 < posOf m e.1 ∧ posOf m e.1 ≤ e.2.length) :
    evF (triggersF m) (.q [ix, popObj E]) = some (.q ((E.flatMap (rowsOf P m)).map entObj)) := by
  have h0 : evF (bin "distl" (.sel 1) (.sel 2)) (.q [ix, popObj E]) =
      some (.q (E.map fun e => .q [ix, e.obj])) := by
    change prim "distl" (.q [ix, .q (E.map Fact.obj)]) = _
    rw [prim_distl, List.map_map]
    rfl
  rw [triggersF, op, evF_comp, each, evF_comp, h0, Option.bind_some, evF_alpha,
    mapM_map_some _ _ (fun e => .q ((rowsOf P m e).map entObj)) E (fun e he => triggerF_correct hi m e (hn e he)),
    Option.map_some, Option.bind_some, evF_prim, prim_concat_map, List.map_flatMap]

/-! ## What a write's triggers move -/

private def pairO (p : String × String) : Obj := .q [.a p.1, .a p.2]

/-- Over ⟨the facts by fact type, anything⟩: each fact of a fact type as its values. -/
private def valuesF (k : String) : Form := each (.prim "tl") (bin "theta:at_key" (.const (.a k)) (.sel 1))

private theorem valuesF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (k : String) (y : Obj)
    (h : ∀ f ∈ P, f.1 = k → f.2.length = 2) :
    evF (valuesF k) (.q [ix, y]) = some (.q ((pairs P k).map pairO)) := by
  have h0 : evF (bin "theta:at_key" (.const (.a k)) (.sel 1)) (.q [ix, y]) = some (popObj (sliceOf P k)) := hi k
  rw [valuesF, each, evF_comp, h0, Option.bind_some, popObj, evF_alpha,
    mapM_map_some _ _ (fun f : Fact => .q (f.2.map .a)) _ (fun f _ => by rw [evF_prim, Fact.obj, prim_tl]),
    Option.map_some]
  congr 2
  have hs : ∀ f ∈ sliceOf P k, f.2.length = 2 := fun f hf => by
    obtain ⟨hp, hk⟩ := List.mem_filter.mp hf
    exact h f hp (by simpa using hk)
  rw [pairs]
  revert hs
  induction sliceOf P k with
  | nil => intro _; rfl
  | cons f fs ih =>
    intro hs
    obtain ⟨n, vs⟩ := f
    have hl := hs _ List.mem_cons_self
    match vs, hl with
    | [a, b], _ =>
      rw [List.map_cons, ih fun g hg => hs g (List.mem_cons_of_mem _ hg)]
      rfl

/-- Over ⟨⟨the triggers, the machine's instances, the Statuses held⟩, each by instance; an instance⟩: the instance, the
Status it holds, the one its triggers leave it in, and the Transitions it passes. -/
private def oneF (m : Machine) : Form :=
  let held := Form.comp (.filter (bin "member" (.sel 2) (.const (atoms (statuses m)))))
    (bin "theta:at_key" (.sel 2) (.comp (.sel 3) (.sel 1)))
  let stands := Form.comp (.cond (.prim "null") (.const (.a m.start)) (.comp (.sel 2) (.sel 1))) held
  let mine := each (.sel 2) (bin "theta:at_key" (.sel 2) (.comp (.sel 1) (.sel 1)))
  bin "apndl" (.sel 2) (.comp (finalF (statuses m)) (.pair stands mine))

def movedObj (r : String × String × String × List String) : Obj := .q [.a r.1, .a r.2.1, .a r.2.2.1, atoms r.2.2.2]

/-- Over ⟨the facts by fact type, the triggers a write brings, in order⟩: the instances of the machine they move
(moved). A write that brings the machine no trigger forms nothing. -/
def movedF (ik cur : String) (m : Machine) : Form :=
  let members := keyedF (.comp (.filter (bin "eq" (.sel 2) (.const (.a m.ty)))) (valuesF ik))
  let beside := bin "distl" (listF [keyedF (.sel 2), members, keyedF (valuesF cur)]) (op "dedup" (each (.sel 1) (.sel 2)))
  let go := Form.comp (.filter (op "not" (op "null" (.sel 4)))) (each (oneF m)
    (.comp (.filter (bin "theta:has_key" (.sel 2) (.comp (.sel 2) (.sel 1)))) beside))
  .comp (.cond (op "null" (.sel 2)) nilF go) (.pair (.sel 1) (triggersF m))

theorem statusOf_mem (P : List Fact) (cur : String) (m : Machine) (x : String) :
    statusOf P cur m x ∈ statuses m := by
  unfold statusOf
  cases h : (pairs P cur).filter fun p => (statuses m).contains p.2 && p.1 == x with
  | nil => exact mem_ddS.mpr List.mem_cons_self
  | cons p ps =>
    have := (List.mem_filter.mp (h ▸ List.mem_cons_self : p ∈ _)).2
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.1

/-- A row of a trigger: the instance the trigger names, with what one of its steps may do. -/
private theorem mem_rowsOf {P : List Fact} {m : Machine} {e : Fact} {r : String × List Step} (h : r ∈ rowsOf P m e) :
    e.1 ∈ kinds m ∧ e.2[posOf m e.1 - 1]? = some r.1 ∧ r.2 ∈ altsOf P m e := by
  unfold rowsOf at h
  split at h
  · next hk =>
    obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact ⟨hk, by simpa using hx, ha⟩
  · cases h

private theorem alts_dst {P : List Fact} {m : Machine} {E : List Fact} {r : String × List Step}
    (h : r ∈ E.flatMap (rowsOf P m)) : ∀ t ∈ r.2, t.dst ∈ statuses m := by
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
  obtain ⟨sts, hs, heq⟩ := List.mem_map.mp (mem_rowsOf he).2.2
  intro t ht
  rw [← heq] at ht
  have := (passes_mem hs t (List.mem_filter.mp ht).1).1
  exact mem_ddS.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, this, by simp⟩))

private theorem oneF_correct {P : List Fact} (cur : String) (m : Machine) (E : List Fact) (x : String) {rx tx sx : Obj}
    (hr : prim "theta:at_key" (.q [.a x, rx]) =
      some (.q (((E.flatMap (rowsOf P m)).filter (·.1 == x)).map entObj)))
    (hs : prim "theta:at_key" (.q [.a x, sx]) = some (.q (((pairs P cur).filter (·.1 == x)).map pairO))) :
    evF (oneF m) (.q [.q [rx, tx, sx], .a x]) = some (movedObj (x, statusOf P cur m x,
      run (((E.flatMap (rowsOf P m)).filter (·.1 == x)).map (·.2)) (statusOf P cur m x))) := by
  let rows := E.flatMap (rowsOf P m)
  have hheld : evF (.comp (.filter (bin "member" (.sel 2) (.const (atoms (statuses m)))))
      (bin "theta:at_key" (.sel 2) (.comp (.sel 3) (.sel 1)))) (.q [.q [rx, tx, sx], .a x]) =
      some (.q (((pairs P cur).filter fun p => (statuses m).contains p.2 && p.1 == x).map pairO)) := by
    have hm : ∀ p, evF (bin "member" (.sel 2) (.const (atoms (statuses m)))) (pairO p) =
        some (tv ((statuses m).contains p.2)) := fun p => member_atoms p.2 (statuses m)
    have h0 : evF (bin "theta:at_key" (.sel 2) (.comp (.sel 3) (.sel 1))) (.q [.q [rx, tx, sx], .a x]) =
        prim "theta:at_key" (.q [.a x, sx]) := rfl
    rw [evF_comp, h0, hs, Option.bind_some, evF_filter _ _ (by
      intro y hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
      rw [hm]
      rfl), List.filter_map]
    have : ((fun y => Core.holds (evF (bin "member" (.sel 2) (.const (atoms (statuses m)))) y)) ∘ pairO) =
        fun p => (statuses m).contains p.2 := by
      funext p
      rw [Function.comp_apply, hm, holds_tv]
    rw [this, List.filter_filter]
  have hstands : evF (.comp (.cond (.prim "null") (.const (.a m.start)) (.comp (.sel 2) (.sel 1)))
      (.comp (.filter (bin "member" (.sel 2) (.const (atoms (statuses m)))))
        (bin "theta:at_key" (.sel 2) (.comp (.sel 3) (.sel 1))))) (.q [.q [rx, tx, sx], .a x]) =
      some (.a (statusOf P cur m x)) := by
    rw [evF_comp, hheld, Option.bind_some, statusOf]
    cases (pairs P cur).filter fun p => (statuses m).contains p.2 && p.1 == x with
    | nil => rfl
    | cons p ps => rfl
  have hmine : evF (each (.sel 2) (bin "theta:at_key" (.sel 2) (.comp (.sel 1) (.sel 1)))) (.q [.q [rx, tx, sx], .a x]) =
      some (.q (((rows.filter (·.1 == x)).map (·.2)).map altsObj)) := by
    have h0 : evF (bin "theta:at_key" (.sel 2) (.comp (.sel 1) (.sel 1))) (.q [.q [rx, tx, sx], .a x]) =
        prim "theta:at_key" (.q [.a x, rx]) := rfl
    rw [each, evF_comp, h0, hr, Option.bind_some, evF_alpha,
      mapM_map_some _ entObj (fun r => altsObj r.2) _ (fun _ _ => rfl), Option.map_some, List.map_map]
    rfl
  have hfin := finalF_correct (statuses m) ((rows.filter (·.1 == x)).map (·.2)) (statusOf P cur m x)
    (statusOf_mem P cur m x) (by
      intro a ha
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
      exact alts_dst (List.mem_filter.mp hr').1)
  rw [oneF, bin, op, evF_comp, evF_pair, show evF (.sel 2) (.q [.q [rx, tx, sx], .a x]) = some (.a x) from rfl,
    Option.bind_some, evF_comp, evF_pair, hstands, Option.bind_some, hmine, Option.bind_some, Option.bind_some, hfin,
    Option.bind_some, Option.bind_some, evF_prim, rowObj, prim_apndl]
  rfl

/-- The form answers the instances the triggers move. -/
theorem movedF_correct {ik cur : String} {P E : List Fact} {ix : Obj} {m : Machine} (hi : Indexed ix P)
    (hf : Fits ik cur P m E) :
    evF (movedF ik cur m) (.q [ix, popObj E]) = some (.q ((moved ik cur P m E).map movedObj)) := by
  let rows := E.flatMap (rowsOf P m)
  have hlen : ∀ k, (pairs P k).length ≤ P.length := fun k =>
    Nat.le_trans (List.length_filterMap_le ..) (List.length_filter_le ..)
  obtain ⟨rx, hrx, hr⟩ := keyed_map rows entObj (·.1) (fun _ => ⟨_, rfl⟩) hf.few.2
  obtain ⟨tx, htx, ht⟩ := keyed_map ((pairs P ik).filter (·.2 == m.ty)) pairO (·.1) (fun _ => ⟨_, rfl⟩)
    (Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le ..) (hlen ik)) hf.few.1)
  obtain ⟨sx, hsx, hs⟩ := keyed_map (pairs P cur) pairO (·.1) (fun _ => ⟨_, rfl⟩)
    (Nat.lt_of_le_of_lt (hlen cur) hf.few.1)
  have h0 : evF (.pair (.sel 1) (triggersF m)) (.q [ix, popObj E]) = some (.q [ix, .q (rows.map entObj)]) := by
    rw [evF_pair, triggersF_correct hi m hf.names]
    rfl
  rw [movedF, evF_comp, h0, Option.bind_some]
  cases hc : rows with
  | nil =>
    rw [evF_cond_T _ _ _ _ (by rfl)]
    have : moved ik cur P m E = [] := by
      change (((ddS (rows.map (·.1))).filter _).map _).filter _ = _
      rw [hc]
      rfl
    rw [this]
    rfl
  | cons r rs =>
    rw [evF_cond_F _ _ _ _ (by rfl), ← hc]
    have hmem : evF (keyedF (.comp (.filter (bin "eq" (.sel 2) (.const (.a m.ty)))) (valuesF ik)))
        (.q [ix, .q (rows.map entObj)]) = some tx := by
      have he : ∀ p, evF (bin "eq" (.sel 2) (.const (.a m.ty))) (pairO p) = some (tv (p.2 == m.ty)) := by
        intro p
        change prim "eq" (.q [.a p.2, .a m.ty]) = _
        rw [prim_eq, beq_atoms]
      rw [keyedF, bin, op, evF_comp, evF_pair, evF_const, Option.bind_some, evF_comp,
        valuesF_correct hi ik _ hf.types, Option.bind_some, evF_filter _ _ (by
          intro y hy
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
          rw [he]
          rfl), List.filter_map, Option.bind_some, Option.bind_some, evF_prim]
      have : ((fun y => Core.holds (evF (bin "eq" (.sel 2) (.const (.a m.ty))) y)) ∘ pairO) = fun p => p.2 == m.ty := by
        funext p
        rw [Function.comp_apply, he, holds_tv]
      rw [this]
      exact htx
    have hcur : evF (keyedF (valuesF cur)) (.q [ix, .q (rows.map entObj)]) = some sx := by
      rw [keyedF, bin, op, evF_comp, evF_pair, evF_const, Option.bind_some, valuesF_correct hi cur _ hf.holds,
        Option.bind_some, Option.bind_some, evF_prim]
      exact hsx
    have hrow : evF (keyedF (.sel 2)) (.q [ix, .q (rows.map entObj)]) = some rx := hrx
    have hxs : evF (op "dedup" (each (.sel 1) (.sel 2))) (.q [ix, .q (rows.map entObj)]) =
        some (.q ((ddS (rows.map (·.1))).map .a)) := by
      rw [op, evF_comp, each, evF_comp, show evF (.sel 2) (.q [ix, .q (rows.map entObj)]) =
        some (.q (rows.map entObj)) from rfl, Option.bind_some, evF_alpha,
        mapM_map_some _ entObj (fun r => .a r.1) rows (fun _ _ => rfl), Option.map_some, Option.bind_some, evF_prim,
        prim_dedup, show rows.map (fun r => Obj.a r.1) = (rows.map (·.1)).map .a by rw [List.map_map]; rfl,
        dedupL_atoms]
    have hbes : evF (bin "distl" (listF [keyedF (.sel 2), keyedF (.comp (.filter (bin "eq" (.sel 2)
        (.const (.a m.ty)))) (valuesF ik)), keyedF (valuesF cur)]) (op "dedup" (each (.sel 1) (.sel 2))))
        (.q [ix, .q (rows.map entObj)]) =
        some (.q ((ddS (rows.map (·.1))).map fun x => .q [.q [rx, tx, sx], .a x])) := by
      have hl : evF (listF [keyedF (.sel 2), keyedF (.comp (.filter (bin "eq" (.sel 2) (.const (.a m.ty))))
          (valuesF ik)), keyedF (valuesF cur)]) (.q [ix, .q (rows.map entObj)]) = some (.q [rx, tx, sx]) := by
        simp only [evF_listF, List.mapM_cons, List.mapM_nil, hrow, hmem, hcur]
        rfl
      rw [bin, op, evF_comp, evF_pair, hl, Option.bind_some, hxs, Option.bind_some, Option.bind_some, evF_prim,
        prim_distl, List.map_map]
      rfl
    have hhas : ∀ x, evF (bin "theta:has_key" (.sel 2) (.comp (.sel 2) (.sel 1))) (.q [.q [rx, tx, sx], .a x]) =
        some (tv ((pairs P ik).contains (x, m.ty))) := by
      intro x
      change prim "theta:has_key" (.q [.a x, tx]) = _
      rw [(ht x).2]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter, beq_iff_eq, List.contains_iff_mem]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
        exact h
      · intro h
        exact ⟨_, ⟨h, rfl⟩, rfl⟩
    have hsel : evF (.comp (.filter (bin "theta:has_key" (.sel 2) (.comp (.sel 2) (.sel 1))))
        (bin "distl" (listF [keyedF (.sel 2), keyedF (.comp (.filter (bin "eq" (.sel 2)
        (.const (.a m.ty)))) (valuesF ik)), keyedF (valuesF cur)]) (op "dedup" (each (.sel 1) (.sel 2)))))
        (.q [ix, .q (rows.map entObj)]) = some (.q (((ddS (rows.map (·.1))).filter fun x =>
          (pairs P ik).contains (x, m.ty)).map fun x => .q [.q [rx, tx, sx], .a x])) := by
      rw [evF_comp, hbes, Option.bind_some, evF_filter _ _ (by
        intro y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        rw [hhas]
        rfl), List.filter_map]
      congr 4
      funext x
      rw [Function.comp_apply, hhas, holds_tv]
    have hnull : ∀ q : String × String × String × List String,
        evF (op "not" (op "null" (.sel 4))) (movedObj q) = some (tv (!q.2.2.2.isEmpty)) := by
      intro q
      change (prim "null" (.q (q.2.2.2.map .a))).bind (evF (.prim "not")) = _
      rw [prim_null, Option.bind_some]
      cases q.2.2.2 <;> rfl
    rw [evF_comp, each, evF_comp, hsel, Option.bind_some, evF_alpha,
      mapM_map_some _ _ (fun x => movedObj (x, statusOf P cur m x,
        run ((rows.filter (·.1 == x)).map (·.2)) (statusOf P cur m x))) _
        (fun x _ => oneF_correct cur m E x (hr x).1 (hs x).1), Option.map_some, Option.bind_some]
    rw [show (((ddS (rows.map (·.1))).filter fun x => (pairs P ik).contains (x, m.ty)).map fun x =>
        movedObj (x, statusOf P cur m x, run ((rows.filter (·.1 == x)).map (·.2)) (statusOf P cur m x))) =
      (((ddS (rows.map (·.1))).filter fun x => (pairs P ik).contains (x, m.ty)).map fun x =>
        (x, statusOf P cur m x, run ((rows.filter (·.1 == x)).map (·.2)) (statusOf P cur m x))).map movedObj by
      rw [List.map_map]; rfl, evF_filter _ _ (by
        intro y hy
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
        rw [hnull]
        rfl), List.filter_map]
    congr 4
    funext q
    rw [Function.comp_apply, hnull, holds_tv]

/-! ## The triggers of one write -/

/-- The triggers a write brings, in the order of the machine's Transitions: a write is a set of facts, so those that
arrive together have no order of their own. -/
def ordered (m : Machine) (E : List Fact) : List Fact := (kinds m).flatMap (sliceOf E)

def orderedF (m : Machine) : Form := catF ((kinds m).map typeF)

theorem orderedF_correct (m : Machine) (E : List Fact) :
    evF (orderedF m) (popObj E) = some (popObj (ordered m E)) := by
  rw [orderedF, cat_map _ typeF (fun k => (sliceOf E k).map Fact.obj) _ (fun k _ => typeF_correct E k), popObj, ordered,
    List.map_flatMap]

/-- Over ⟨the facts by fact type, the triggers a write brings⟩: the instances of the machine they move. -/
def moveF (ik cur : String) (m : Machine) : Form :=
  .comp (movedF ik cur m) (.pair (.sel 1) (.comp (orderedF m) (.sel 2)))

theorem moveF_correct {ik cur : String} {P E : List Fact} {ix : Obj} {m : Machine} (hi : Indexed ix P)
    (hf : Fits ik cur P m (ordered m E)) :
    evF (moveF ik cur m) (.q [ix, popObj E]) = some (.q ((moved ik cur P m (ordered m E)).map movedObj)) := by
  rw [moveF, evF_comp, evF_pair, evF_comp, show evF (.sel 1) (.q [ix, popObj E]) = some ix from rfl,
    show evF (.sel 2) (.q [ix, popObj E]) = some (popObj E) from rfl, Option.bind_some, Option.bind_some,
    orderedF_correct, Option.bind_some, Option.bind_some, movedF_correct hi hf]

/-- Only an instance that a trigger names moves. -/
theorem moved_named {ik cur : String} {P E : List Fact} {m : Machine} {r : String × String × String × List String}
    (h : r ∈ moved ik cur P m E) : ∃ e ∈ E, e.1 ∈ kinds m ∧ e.2[posOf m e.1 - 1]? = some r.1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_ddS.mp (List.mem_filter.mp hx).1)
  obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp hy
  obtain ⟨hk, hz, _⟩ := mem_rowsOf hr
  exact ⟨e, he, hk, hz⟩

/-- What a write reads of the machine's facts: whether each instance its triggers name is one of the machine's, the
Status it holds, and the facts that tell the guards of those triggers. Facts that agree on these move the same. -/
theorem moved_congr {ik cur : String} {P Q E : List Fact} {m : Machine}
    (guards : ∀ e ∈ E, ∀ st ∈ m.steps, permits P st.tr e = permits Q st.tr e)
    (members : ∀ e ∈ E, ∀ x ∈ e.2, (pairs P ik).contains (x, m.ty) = (pairs Q ik).contains (x, m.ty))
    (stands : ∀ e ∈ E, ∀ x ∈ e.2, statusOf P cur m x = statusOf Q cur m x) :
    moved ik cur P m E = moved ik cur Q m E := by
  have rows : E.flatMap (rowsOf P m) = E.flatMap (rowsOf Q m) := by
    apply flatMap_congr'
    intro e he
    have : altsOf P m e = altsOf Q m e :=
      List.map_congr_left fun sts hs => List.filter_congr fun st ht => guards e he st (passes_mem hs st ht).1
    rw [rowsOf, rowsOf, this]
  have named : ∀ x ∈ ddS ((E.flatMap (rowsOf Q m)).map (·.1)), ∃ e ∈ E, x ∈ e.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_ddS.mp hx)
    obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp hy
    exact ⟨e, he, List.mem_of_getElem? (mem_rowsOf hr).2.1⟩
  unfold moved
  simp only [rows]
  congr 1
  rw [List.filter_congr (q := fun x => (pairs Q ik).contains (x, m.ty)) (fun x hx => by
    obtain ⟨e, he, hxe⟩ := named x hx
    exact members e he x hxe)]
  apply List.map_congr_left
  intro x hx
  obtain ⟨e, he, hxe⟩ := named x (List.mem_filter.mp hx).1
  rw [stands e he x hxe]

/-- What moves an instance (Proposition 2): the form's answer, its Status as the paper's live machine's over the
triggers that arrive, one step for each and one more at the end of a nested machine, one machine where none is nested and
every guard is met, that no other instance moves, and all that a move reads. -/
structure Sound : Prop where
  form : ∀ {ik cur P E ix m}, Indexed ix P → Fits ik cur P m (ordered m E) →
    evF (moveF ik cur m) (.q [ix, popObj E]) = some (.q ((moved ik cur P m (ordered m E)).map movedObj))
  step : ∀ {P : List Fact} {m : Machine} {e : Fact} {sts : List Step}, sts ∈ altsOf P m e → ∀ τ s,
    Admissibility.step (schemaOf sts) s ⟨τ, e.1⟩ = ((sts.find? (·.src == s)).map (·.dst)).getD s
  live : ∀ (P : List Fact) (m : Machine) (τ : Fact → Nat) (E : List Fact) (s : String),
    (run (E.flatMap (altsOf P m)) s).1 = E.foldl (fun s e =>
      (altsOf P m e).foldl (fun s sts => Admissibility.step (schemaOf sts) s ⟨τ e, e.1⟩) s) s
  ungated : ∀ (P : List Fact) (m : Machine) (τ : Fact → Nat) (E : List Fact) (s : String), m.ends = [] →
    (∀ e ∈ E, ∀ st ∈ m.steps, permits P st.tr e = true) → (run (E.flatMap (altsOf P m)) s).1 =
      Admissibility.live (schemaOf m.steps) s (E.map fun e => ⟨τ e, e.1⟩)
  named : ∀ {ik cur P E m r}, r ∈ moved ik cur P m E → ∃ e ∈ E, e.1 ∈ kinds m ∧ e.2[posOf m e.1 - 1]? = some r.1
  reads : ∀ {ik cur P Q E m}, (∀ e ∈ E, ∀ st ∈ m.steps, permits P st.tr e = permits Q st.tr e) →
    (∀ e ∈ E, ∀ x ∈ e.2, (pairs P ik).contains (x, m.ty) = (pairs Q ik).contains (x, m.ty)) →
    (∀ e ∈ E, ∀ x ∈ e.2, statusOf P cur m x = statusOf Q cur m x) → moved ik cur P m E = moved ik cur Q m E

theorem sound : Sound := ⟨moveF_correct, step_alts, run_live, run_ungated, moved_named, moved_congr⟩

end Core.Serve.Moves
