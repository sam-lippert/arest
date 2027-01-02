import LambdaHost.Core.ProgramSteps
import LambdaHost.Core.Standing

/-! # How long SQLite's driver takes to answer a lookup

A program asks its store by file:at and file:read of lambda/base, these ask the fact type's place, and the place sends one
statement to the database (Core/SqliteDriver.lean). Here that is counted, with the statement as one step: a lookup takes a
number of steps that depends on the program and on the values asked, and on nothing that the store holds (sqlite_looked). So
of the database alone is left to say that it answers each statement with the rows it holds, and how many those are. -/
namespace Core.Reach
open Mu Algebra

/-- A tariff with what some operations take and answer besides. -/
def Tariff.plus (T : Tariff) (s m : String → Nat → Nat) (hs : ∀ p {a b}, a ≤ b → s p a ≤ s p b) (hm : ∀ p {a b}, a ≤ b → m p a ≤ m p b) : Tariff where
  steps p n := T.steps p n + s p n
  size p n := T.size p n + m p n
  stepsUp p _ _ h := Nat.add_le_add (T.stepsUp p h) (hs p h)
  sizeUp p _ _ h := Nat.add_le_add (T.sizeUp p h) (hm p h)
theorem Tariff.plus_le {T : Tariff} {s m : String → Nat → Nat} {hs hm} : T.Le (T.plus s m hs hm) := ⟨fun _ _ => Nat.le_add_right _ _, fun _ _ => Nat.le_add_right _ _⟩

/-- And with definitions over it. -/
def Tariff.also (G : Tariff) (ds : List Written) : Tariff :=
  G.plus (ofName ds (stepsOver (library G))) (ofName ds (sizeOver (library G)))
    (fun p _ _ h => ofName_up (fun d => stepsOver_up _ d) p h) (fun p _ _ h => ofName_up (fun d => sizeOver_up _ d) p h)

theorem Tariff.also_le {G : Tariff} {ds : List Written} : G.Le (G.also ds) := ⟨fun _ _ => Nat.le_add_right _ _, fun _ _ => Nat.le_add_right _ _⟩

theorem FairGiven.up {G G' : Tariff} (le : G.Le G') (f : FairGiven G) : FairGiven G' := fun p hp x v h =>
  ⟨Nat.le_trans (f p hp x v h).1 (le.steps p _), Nat.le_trans (f p hp x v h).2 (le.size p _)⟩

/-- A definition answers by its name what its form does, within what the larger tariff says of it. -/
theorem also_runs {defs : Defs} {reg : Reg} {G : Tariff} {ds : List Written} {d : Written} (hd : d ∈ ds)
    (takes : Takes defs reg d.name d.form.toV d.more d.times) {x v : Obj} (h : Runs defs reg (library G) d.form x v) :
    ∃ j, Steps.Steps defs reg (.s d.name) x.toV v.toV j ∧ j ≤ (G.also ds).steps d.name (mass x) ∧ mass v ≤ (G.also ds).size d.name (mass x) := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨i, hi, hs⟩ := takes _ _ _ hj
  have a := ofName_ge (g := stepsOver (library G)) hd (mass x)
  have b := ofName_ge (g := sizeOver (library G)) hd (mass x)
  have c := Nat.mul_le_mul_left d.times h1
  simp only [stepsOver] at a; simp only [sizeOver] at b
  refine ⟨i, hs, ?_, ?_⟩
  · show i ≤ G.steps _ _ + ofName ds (stepsOver (library G)) _ _; omega
  · show _ ≤ G.size _ _ + ofName ds (sizeOver (library G)) _ _; omega
theorem also_prim {defs : Defs} {reg : Reg} {G : Tariff} {ds : List Written} {d : Written} (hd : d ∈ ds) (hn : d.name ∉ ours) (hp : primV d.name = .s d.name)
    (takes : Takes defs reg d.name d.form.toV d.more d.times) {x v : Obj} (h : Runs defs reg (library G) d.form x v) :
    Runs defs reg (library (G.also ds)) (.prim d.name) x v := by
  obtain ⟨j, hj, h1, h2⟩ := also_runs hd takes h
  refine ⟨j, by rw [Form.toV, hp]; exact hj, ?_, ?_⟩
  · rw [cost, (library_of hn).1]; exact h1
  · rw [most, (library_of hn).2]; exact h2
end Core.Reach

namespace Core.Sql
open Mu Algebra Reach JoinForm Made Files
open Reach (Calc Steady Calc.R)

/-! ## What the driver answers, in any way of answering -/

section
variable {c : Calc} (w : Steady c)
include w

theorem asked_in {sql : String} {ps : Form} {X op db v ys : Obj} {xs : List Obj} (hX : X = .q (op :: db :: xs)) (hp : evF ps X = some ys)
    (pure_ : ps.usesDedup = false) (h : c.R (.prim "sqlite:query") (.q [db, .a sql, ys]) v) : c.R (askedF sql ps) X v := by
  subst hX
  exact .comp w (.cons w (.pure (v := db) w rfl rfl) (.cons w (.const w) (.cons w (.pure w pure_ hp) (.nil w)))) h

theorem values_in (quoted : ∀ x, c.R (.prim "quote_str") (.a x) (.a (Quoted.quote x))) (xs : List String) : c.R valuesF (.q (xs.map .a)) (boundO xs) := by
  cases xs with
  | nil => exact .when (b := true) w rfl rfl (fun _ => .const w) (fun h => by cases h)
  | cons x xs =>
    refine .when (b := false) w rfl rfl (fun h => by cases h) fun _ => ?_
    cases xs with
    | nil => exact .when (b := true) w rfl rfl (fun _ => .pair w (.const w) (.pure w rfl rfl)) (fun h => by cases h)
    | cons y ys =>
      refine .when (b := false) w rfl rfl (fun h => by cases h) fun _ => .pair w (.const w) (.cons w ?_ (.nil w))
      have each_ := Calc.R.comp w (.pure (f := .prim "id") (x := .q ((x :: y :: ys).map .a)) w rfl (by rw [evF_prim, prim_id]))
        (.each (f := .prim "quote_str") (enc := Obj.a) (out := .a ∘ Quoted.quote) w fun x _ => quoted x)
      rw [← List.map_map] at each_
      exact .comp w (.pair w (.const w) (.cons w (.const w) (.cons w (.comp w (.pair w (.const w) each_)
        (w.implode "," _)) (.cons w (.const w) (.nil w))))) (w.implode "" ["[", ",".intercalate ((x :: y :: ys).map Quoted.quote), "]"])

theorem roles_in {X v : Obj} {n : Nat} {one many : String} (hn : evF (.sel 3) X = some (.n n)) (h : c.R (amongF one many) X v) :
    ∀ rs : List (Nat × String × String), rs.find? (·.1 == n) = some (n, one, many) → c.R (rolesF rs) X v
  | [], f => by cases f
  | (m, o, t) :: rs, f => by
    have test : evF (eqF (.sel 3) (.const (.n m))) X = some (tv (m == n)) := by
      rw [eqF, evF_comp, evF_pair, hn, evF_const]
      simp [evF_prim, prim, Obj.beq, Bool.beq_comm]
    refine .when (b := m == n) w rfl test (fun e => ?_) fun e => ?_
    · rw [List.find?_cons, e] at f
      cases f; exact h
    · rw [List.find?_cons, e] at f
      exact roles_in hn h rs f

theorem at_in (p : Projection) {k into : String} {db : Obj} {j : Nat} {col : String} (hc : p.columns[j]? = some col) {rows : List String → Obj}
    (none_ : rows [] = .q [])
    (one : ∀ x, c.R (.prim "sqlite:query") (.q [db, .a (p.selectCols p.columns (some col)), .q [.a x]]) (rows [x]))
    (many : ∀ xs, c.R (.prim "sqlite:query") (.q [db, .a (p.among col), .q [.a (listText xs)]]) (rows xs)) (xs : List String) :
    c.R (p.servedF k into) (.q [.a "at", db, .n (j + 1), boundO xs]) (rows xs) := by
  refine .when (b := true) w rfl rfl (fun _ => ?_) (fun h => by cases h)
  cases xs with
  | nil => rw [none_]; exact .when (b := true) w rfl rfl (fun _ => .const w) (fun h => by cases h)
  | cons x xs =>
    refine .when (b := false) w rfl (by cases xs <;> rfl) (fun h => by cases h) fun _ => ?_
    refine roles_in w rfl ?_ _ (reads_find p hc)
    cases xs with
    | nil => exact .when (b := true) w rfl rfl (fun _ => asked_in w rfl rfl rfl (one x)) (fun h => by cases h)
    | cons y ys => exact .when (b := false) w rfl rfl (fun h => by cases h) fun _ => asked_in w rfl rfl rfl (many _)

theorem read_in (p : Projection) {k into : String} {db v : Obj}
    (h : c.R (.prim "sqlite:query") (.q [db, .a (p.selectCols p.columns), .q []]) v) : c.R (p.servedF k into) (.q [.a "read", db]) v :=
  .when (b := false) w rfl rfl (fun h => by cases h) fun _ => .when (b := true) w rfl rfl (fun _ => asked_in w rfl rfl rfl h)
    (fun h => by cases h)

/-- The place of the fact type that a request names, by its name. -/
theorem place_in {i : Nat} {x y v : Obj} {k : String} {g : Form} (hk : evF (.sel i) x = some (.a k)) (hg : c.R g x y) (h : c.C (Files.named k) y v) :
    c.R (.comp (.prim "apply") (.pair (nameF "place " i) g)) x v := by
  refine .comp w (.pair w (.pure w rfl ?_) hg) (w.apply h)
  rw [nameF, evF_comp, evF_pair, hk, evF_const]
  rw [Option.bind_some, Option.bind_some, Option.bind_some, evF_prim, show Obj.q [.a "place ", .a k] = .q (["place ", k].map .a) from rfl,
    Nested.prim_join, Nested.given_join]
  simp [Files.named, String.join]
end

/-! ## What is asked of the database holds the values -/

theorem esc_some (c : Char) : 1 ≤ (Quoted.esc c).length := by
  unfold Quoted.esc Quoted.control; repeat' split
  all_goals simp
theorem quote_long (t : String) : t.length + 2 ≤ (Quoted.quote t).length := by
  have : ∀ cs : List Char, cs.length ≤ (cs.flatMap Quoted.esc).length := by
    intro cs
    induction cs with
    | nil => exact Nat.le_refl _
    | cons c cs ih => have := esc_some c; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have := this t.toList
  rw [String.length_toList] at this
  simp only [Quoted.quote, Quoted.quoted, String.length_ofList, List.length_cons, List.length_append, List.length_nil]; omega
theorem intercalate_long (sep : String) : ∀ ys : List String, (ys.map String.length).sum ≤ (sep.intercalate ys).length
  | [] => by simp
  | [y] => by simp
  | y :: z :: ys => by
    have := intercalate_long sep (z :: ys)
    rw [String.intercalate_cons_cons, String.length_append, String.length_append, List.map_cons, List.sum_cons]; omega
theorem listText_long (xs : List String) : mass (.q (xs.map .a)) ≤ mass (.q [.a (listText xs)]) := by
  have a := intercalate_long "," (xs.map Quoted.quote)
  have b := intercalate_long "" ["[", ",".intercalate (xs.map Quoted.quote), "]"]
  have c : ∀ ys : List String, ys.length + (ys.map String.length).sum ≤ ((ys.map Quoted.quote).map String.length).sum := by
    intro ys
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih => have := quote_long y; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have d := c xs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b
  rw [mass_q, mass_q, massL_map_texts]
  simp only [massL, mass, listText]; omega

/-! ## The driver's tariff -/

/-- What a definition takes at an operand, and nothing where it answers nothing. -/
noncomputable def stepsAt (defs : Defs) (reg : Reg) (k : String) (x : Obj) : Nat := ((DenK defs reg (.s k) x.toV).map (·.2)).getD 0
def quotedMass : Obj → Nat
  | .a s => mass (.a (Quoted.quote s))
  | _ => 0

/-- The operations that the driver is made of: a statement to the database is one step, and its answer holds what S says of the
values it is asked with. -/
noncomputable def askedG (defs : Defs) (reg : Reg) (S : Nat → Nat) (up : ∀ {a b}, a ≤ b → S a ≤ S b) : Tariff :=
  givenTariff.plus
    (fun p n => if p = "rmap:runs" then 165 + 361 * n else if p = "implode" then 1 else if p = "sqlite:query" then 1
      else if p = "quote_str" then greatest (stepsAt defs reg "quote_str") n else 0)
    (fun p n => if p = "rmap:runs" then 2 * n else if p = "implode" then 1 + n + n * n else if p = "sqlite:query" then S n
      else if p = "quote_str" then greatest quotedMass n else 0)
    (fun p a b h => by have := greatest_up (stepsAt defs reg "quote_str") h; repeat' split
                       all_goals omega)
    (fun p a b h => by have := greatest_up quotedMass h; have := Nat.mul_le_mul h h; have := up h; repeat' split
                       all_goals omega)

/-- Where a fact type is, as a definition. -/
def placeW (more : String → Nat) (x : Place) : Written := ⟨Files.named x.ft, x.reads.servedF x.ft x.into, more (Files.named x.ft), 2⟩

section tariffs
variable (defs : Defs) (reg : Reg) (ps : List Place) (more : String → Nat) (S : Nat → Nat) (up : ∀ {a b}, a ≤ b → S a ≤ S b)
def firstW : List Written := ⟨"file:values", valuesF, 1, 1⟩ :: ps.map (placeW more)
noncomputable def d1 : Tariff := (askedG defs reg S up).also (firstW ps more)
/-- apply, which asks a place by its name. -/
noncomputable def d2 : Tariff :=
  (d1 defs reg ps more S up).plus
    (fun p n => if p = "apply" then ((firstW ps more).map fun d => (d1 defs reg ps more S up).steps d.name n + 1).sum else 0)
    (fun p n => if p = "apply" then ((firstW ps more).map fun d => (d1 defs reg ps more S up).size d.name n).sum else 0)
    (fun p a b h => by split
                       · exact sum_up fun d _ => Nat.succ_le_succ ((d1 defs reg ps more S up).stepsUp d.name h)
                       · exact Nat.le_refl _)
    (fun p a b h => by split
                       · exact sum_up fun d _ => (d1 defs reg ps more S up).sizeUp d.name h
                       · exact Nat.le_refl _)
def secondW : List Written := [⟨"file:among", Files.amongF, 1, 1⟩, ⟨"file:read", Files.readF, 1, 1⟩]
noncomputable def d3 : Tariff := (d2 defs reg ps more S up).also secondW
def thirdW : List Written := [⟨"file:at", Files.atF, 1, 1⟩]
noncomputable def d4 : Tariff := (d3 defs reg ps more S up).also thirdW

/-- **The driver's pace**: what the program's places and S make of it. -/
noncomputable def pace : Pace where
  steps n := (d4 defs reg ps more S up).steps "file:at" n + (d4 defs reg ps more S up).steps "file:read" n
  size := S
  stepsUp h := Nat.add_le_add ((d4 defs reg ps more S up).stepsUp _ h) ((d4 defs reg ps more S up).stepsUp _ h)
  sizeUp := up
end tariffs

theorem named_apart (k : String) : Files.named k ∉ ours ∧ Files.named k ≠ "apply" := by
  have t : Change.tag (Files.named k) = "plac".toList := by rw [Files.named, Change.tag_append (by decide)]; rfl
  have no : ∀ p ∈ "apply" :: ours, Change.tag p ≠ "plac".toList := by decide +kernel
  exact ⟨fun h => no _ (List.mem_cons_of_mem _ h) t, fun h => no _ List.mem_cons_self (h ▸ t)⟩

set_option maxRecDepth 8000 in
private theorem asked_core : coreTable["file:read"]? = some L.«file:read» ∧ coreTable["file:among"]? = some L.«file:among» ∧
    coreTable["file:at"]? = some L.«file:at» := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

section
variable {defs : Defs} {reg : Reg} {S : Nat → Nat} {up : ∀ {a b}, a ≤ b → S a ≤ S b}

/-- Every tariff from the driver's operations on gives a way of answering. -/
theorem asked_steady (hB : OnBase defs) {G : Tariff} (le : (askedG defs reg S up).Le G) : Steady (paying defs reg (library G) 0 0) :=
  have at' : ∀ p n, (givenTariff.steps p n + _ ≤ G.steps p n) ∧ (givenTariff.size p n + _ ≤ G.size p n) := fun p n => ⟨le.steps p n, le.size p n⟩
  paying_steady hB (givenTariff_fair.up (Tariff.Le.trans Tariff.plus_le le))
    (fun n => ⟨Nat.le_trans (Nat.le_add_left _ _) (at' "rmap:runs" n).1, Nat.le_trans (Nat.le_add_left _ _) (at' "rmap:runs" n).2⟩)
    (fun n => ⟨Nat.le_trans (Nat.le_add_left _ _) (at' "implode" n).1, Nat.le_trans (Nat.le_add_left _ _) (at' "implode" n).2⟩) 0 0

theorem quote_in (hB : OnBase defs) {G : Tariff} (le : (askedG defs reg S up).Le G) (x : String) :
    Runs defs reg (library G) (.prim "quote_str") (.a x) (.a (Quoted.quote x)) := by
  have h : Den defs reg (.s "quote_str") (Obj.a x).toV = some (Obj.a (Quoted.quote x)).toV := Quoted.Den_quote hB.quoteDefs x
  obtain ⟨k, hk⟩ := Steps.Steps.den_iff.mpr h
  have e : stepsAt defs reg "quote_str" (.a x) = k := by rw [stepsAt, DenK_iff.mpr hk]; rfl
  have a := greatest_ge (stepsAt defs reg "quote_str") (.a x)
  have b := greatest_ge quotedMass (.a x)
  refine ⟨k, hk, ?_, ?_⟩
  · show k ≤ (library G).steps "quote_str" _
    rw [(library_of (p := "quote_str") (by decide)).1]
    exact Nat.le_trans (Nat.le_trans (e ▸ a) (Nat.le_add_left _ _)) (le.steps "quote_str" _)
  · show _ ≤ (library G).size "quote_str" _
    rw [(library_of (p := "quote_str") (by decide)).2]
    exact Nat.le_trans (Nat.le_trans b (Nat.le_add_left _ _)) (le.size "quote_str" _)

/-- A statement to the database is a step. -/
theorem query_in {G : Tariff} (le : (askedG defs reg S up).Le G) (hq : defs["sqlite:query"]? = none) {x v : Obj}
    (h : Ans defs reg (.prim "sqlite:query") x v) (few : mass v ≤ S (mass x)) : Runs defs reg (library G) (.prim "sqlite:query") x v := by
  refine ⟨1, steps_atom hq (by decide) h, ?_, ?_⟩
  · show 1 ≤ (library G).steps "sqlite:query" _
    rw [(library_of (p := "sqlite:query") (by decide)).1]
    exact Nat.le_trans (Nat.le_add_left _ _) (le.steps "sqlite:query" _)
  · show _ ≤ (library G).size "sqlite:query" _
    rw [(library_of (p := "sqlite:query") (by decide)).2]
    exact Nat.le_trans (Nat.le_trans few (Nat.le_add_left _ _)) (le.size "sqlite:query" _)

/-- What a program has of its store: the driver's definitions as the driver's file says them, and where each fact type is, as
the census writes it. -/
structure Drives (defs : Defs) (reg : Reg) (ps : List Place) : Prop where
  driver : ∀ p ∈ driver, defs[p.1]? = some p.2
  host : defs["sqlite:query"]? = none
  places : ∀ x ∈ ps, x.fits = true ∧ Takes defs reg (Files.named x.ft) (Made.madeV "kind:table" x.obj) 0 2

theorem Drives.takes (hB : OnBase defs) {ps : List Place} (h : Drives defs reg ps) :
    ∃ more : String → Nat, ∀ d ∈ firstW ps more, Takes defs reg d.name d.form.toV d.more d.times := by
  have each : ∀ x ∈ ps, ∃ a, Takes defs reg (Files.named x.ft) (x.reads.servedF x.ft x.into).toV a 2 := fun x hx => by
    obtain ⟨fits, hk⟩ := h.places x hx
    simp only [Place.fits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at fits
    exact takes_kind hB.baseDefs hB.coreDefs (ext_some hB Files.made_core) hk (takes_lam hB.baseDefs (.of_def (h.driver _ (.head _)))) rfl
      (mk_table x.reads x.ft x.into fits.2 fits.1)
  classical
  let a : Place → Nat := fun x => if h : ∃ a, Takes defs reg (Files.named x.ft) (x.reads.servedF x.ft x.into).toV a 2 then Classical.choose h else 0
  refine ⟨fun n => ((ps.filter (Files.named ·.ft == n)).map a).sum, fun d hd => ?_⟩
  rcases List.mem_cons.mp hd with rfl | hd
  · exact takes_less hB.baseDefs (h.driver _ (.tail _ (.head _))) (less_lam hB.baseDefs _)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have t : Takes defs reg (Files.named x.ft) (x.reads.servedF x.ft x.into).toV (a x) 2 := by
      show Takes defs reg _ _ (if h : _ then Classical.choose h else 0) 2
      rw [dite_eq_left (each x hx)]; exact Classical.choose_spec (each x hx)
    exact Change.Takes.more t (sum_ge (g := a) (List.mem_filter.mpr ⟨hx, beq_self_eq_true _⟩))

/-- **SQLite's driver answers a lookup at a pace that the program and the values asked fix.** What the database holds stands in
it by S alone: how much it answers for values that hold so much. -/
theorem sqlite_looked (hB : OnBase defs) {ps : List Place} (h : Drives defs reg ps) : ∃ more : String → Nat,
    ∀ (S : Nat → Nat) (up : ∀ {a b}, a ≤ b → S a ≤ S b) {Pl : String × Option Nat → Prop} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
      {role : String → Nat → List String → List (List String)} {all : String → List (List String)}, Publication.Stored defs reg ps db w O role all →
      (∀ k j, Pl (k, some (j + 1)) → ∃ x ∈ ps, x.ft = k ∧ ∃ col, x.reads.columns[j]? = some col) → (∀ k, Pl (k, none) → ∃ x ∈ ps, x.ft = k) →
      (∀ k j, Pl (k, some (j + 1)) → ∀ xs : List String, mass (.q ((role k j xs).map row)) ≤ S (mass (.q (xs.map .a)))) →
      (∀ k, Pl (k, none) → mass (.q ((all k).map row)) ≤ S 0) →
      Change.Looked defs reg (pace defs reg ps more S up) Pl db w O role all := by
  obtain ⟨more, takes⟩ := h.takes hB (reg := reg)
  refine ⟨more, fun S up {Pl db w O role all} store places wholes few whole => ?_⟩
  have l1 : (askedG defs reg S up).Le (d1 defs reg ps more S up) := Tariff.also_le
  have l2 : (d1 defs reg ps more S up).Le (d2 defs reg ps more S up) := ⟨fun _ _ => Nat.le_add_right _ _, fun _ _ => Nat.le_add_right _ _⟩
  have l3 : (d2 defs reg ps more S up).Le (d3 defs reg ps more S up) := Tariff.also_le
  have l4 : (d3 defs reg ps more S up).Le (d4 defs reg ps more S up) := Tariff.also_le
  have w0 := asked_steady (reg := reg) hB (.refl (askedG defs reg S up))
  have w2 := asked_steady (reg := reg) hB (l1.trans l2)
  have w3 := asked_steady (reg := reg) hB (l1.trans (l2.trans l3))
  have values : ∀ xs : List String, Runs defs reg (library (d1 defs reg ps more S up)) (.prim "file:values") (.q (xs.map .a)) (boundO xs) := fun xs =>
    also_prim (d := ⟨"file:values", valuesF, 1, 1⟩) List.mem_cons_self (by decide) rfl (takes _ List.mem_cons_self)
      (values_in w0 (quote_in hB (.refl _)) xs)
  have asks : ∀ x ∈ ps, ∀ {y v : Obj}, Runs defs reg (library (askedG defs reg S up)) (x.reads.servedF x.ft x.into) y v →
      (paying defs reg (library (d2 defs reg ps more S up)) 0 0).C (Files.named x.ft) y v := fun x hx y v r => by
    have hd : placeW more x ∈ firstW ps more := List.mem_cons_of_mem _ (List.mem_map_of_mem hx)
    obtain ⟨j, hj, a, b⟩ := also_runs hd (takes _ hd) r
    have c := sum_ge (g := fun d : Written => (d1 defs reg ps more S up).steps d.name (mass y) + 1) hd
    have d := sum_ge (g := fun d : Written => (d1 defs reg ps more S up).size d.name (mass y)) hd
    refine ⟨j, hj, ?_, ?_⟩
    · rw [(library_of (p := "apply") (by decide)).1]
      exact Nat.le_trans (Nat.le_trans (Nat.succ_le_succ a) c) (Nat.le_add_left _ _)
    · rw [(library_of (p := "apply") (by decide)).2]
      exact Nat.le_trans (Nat.le_trans b d) (Nat.le_add_left _ _)
  have core : ∀ {k : String} {v : V} {f : Form}, coreTable[k]? = some v → v = f.lam.toV → Takes defs reg k f.toV 1 1 := fun hk hv =>
    takes_less hB.baseDefs (ext_some hB hk) (hv ▸ less_lam hB.baseDefs _)
  have mono : ∀ {a b : Obj}, mass a ≤ mass b → S (mass a) ≤ S (mass b) := fun h => up h
  have at' : ∀ {k : String} {j : Nat}, Pl (k, some (j + 1)) → ∀ xs : List String,
      Runs defs reg (library (d4 defs reg ps more S up)) (.prim "file:at") (.q [db, .a k, .n (j + 1), .q (xs.map .a)]) (.q ((role k j xs).map row)) := by
    intro k j hk xs
    obtain ⟨x, hx, rfl, col, hc⟩ := places k j hk
    have none_ : Obj.q ((role x.ft j []).map row) = .q [] := by
      have : role x.ft j [] = [] := List.eq_nil_iff_forall_not_mem.mpr fun vs hv => by cases ((store.heldAt _ _ _ _).mp hv).2
      rw [this]; rfl
    have place := at_in w0 x.reads (k := x.ft) (into := x.into) hc (rows := fun xs => .q ((role x.ft j xs).map row)) (db := db) none_
      (fun v => query_in (.refl _) h.host (store.byOne x hx j col hc v) (Nat.le_trans (few _ _ hk [v]) (mono (by simp only [mass, massL, List.map_cons, List.map_nil]; omega))))
      (fun vs => query_in (.refl _) h.host (store.bySeveral x hx j col hc vs) (Nat.le_trans (few _ _ hk vs) (mono (Nat.le_trans (listText_long vs)
        (by simp only [mass, massL]; omega))))) xs
    have among : Runs defs reg (library (d3 defs reg ps more S up)) (.prim "file:among") (.q [db, .a x.ft, .n (j + 1), boundO xs]) (.q ((role x.ft j xs).map row)) :=
      also_prim (d := ⟨"file:among", Files.amongF, 1, 1⟩) List.mem_cons_self (by decide) rfl (core asked_core.2.1 Files.are_lambdas.2.1)
        (place_in w2 (i := 2) (k := x.ft) (y := .q [.a "at", db, .n (j + 1), boundO xs]) rfl (.pure w2 rfl rfl) (asks x hx place))
    have asked : (paying defs reg (library (d3 defs reg ps more S up)) 0 0).R Files.atF (.q [db, .a x.ft, .n (j + 1), .q (xs.map .a)]) (.q ((role x.ft j xs).map row)) :=
      .comp w3 (.cons w3 (.pure w3 rfl rfl) (.cons w3 (.pure w3 rfl rfl) (.cons w3 (.pure w3 rfl rfl)
        (.cons w3 (.comp w3 (.pure (v := .q (xs.map .a)) w3 rfl rfl) ((values xs).up (library_up (l2.trans l3)))) (.nil w3))))) among
    exact also_prim (d := ⟨"file:at", Files.atF, 1, 1⟩) List.mem_cons_self (by decide) rfl (core asked_core.2.2 Files.are_lambdas.2.2.1) asked
  have all' : ∀ k, Pl (k, none) → Runs defs reg (library (d4 defs reg ps more S up)) (.prim "file:read") (.q [db, .a k]) (.q ((all k).map row)) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := wholes k hk
    have place := read_in w0 x.reads (k := x.ft) (into := x.into) (query_in (.refl _) h.host (store.ofAll x hx) (Nat.le_trans (whole _ hk) (up (Nat.zero_le _))))
    exact (also_prim (d := ⟨"file:read", Files.readF, 1, 1⟩) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) rfl (core asked_core.1 Files.are_lambdas.1)
      (place_in w2 (i := 2) (k := x.ft) (y := .q [.a "read", db]) rfl (.pure w2 rfl rfl) (asks x hx place))).up (library_up l4)
  exact {
    at_ := fun {k j} hk xs => by
      obtain ⟨n, hn, le, _⟩ := at' hk xs
      rw [cost, (library_of (p := "file:at") (by decide)).1] at le
      exact ⟨n, Nat.le_trans le (Nat.le_add_right _ _), hn, Nat.le_trans (few k j hk xs) (up (by simp only [mass, massL]; omega))⟩
    ofAll := fun k hk => by
      obtain ⟨n, hn, le, _⟩ := all' k hk
      rw [cost, (library_of (p := "file:read") (by decide)).1] at le
      exact ⟨n, Nat.le_trans le (Nat.le_add_left _ _), hn, Nat.le_trans (whole k hk) (up (Nat.zero_le _))⟩
    heldAt := store.heldAt
    held := store.held
    wide := store.wide }
end
end Core.Sql
