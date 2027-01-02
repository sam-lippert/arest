import LambdaHost.Core.FormNames

/-! # What the definitions of an app name

A definition asks others by their names. Those of an app stand in layers: what reads a state asks the store alone; what the
mandatory constraints owe asks that too; and every other definition of a fact type, a constraint or an aggregate asks those
two. So each is counted once those below it are. -/
namespace Core.Reach

section
variable {K : String → Prop} (k : ∀ p ∈ basic, K p)
include k

/-! ## A state, and the joins over it -/

open Change in
theorem names_ask : Names K Change.askF := by unfold Change.askF op; form_names
open Change in
theorem names_held : Names K Change.heldF := names_closed k (by decide +kernel)
open Change in
theorem names_state {a b c : Form} (ha : Names K a) (hb : Names K b) (hc : Names K c) : Names K (stateF a b c) := by
  have : Names K byTypeF := names_closed k (by decide +kernel)
  unfold stateF; form_names

variable (ka : K "change:ask") (kh : K "change:held")
include ka kh

open Change in
theorem names_at (ft : String) (j : Option Nat) : Names K (atF ft j) := by unfold atF; cases j <;> form_names
open Change in
theorem names_legAt (E : Setting) (B : List Nat) (l : Join.Leg) : Names K (legAtF E B l) := by
  have a := names_at k ka kh l.ft (roleOf E B l)
  have b := names_leg k (names_rows k) B l
  have c : Names K (valuesF B l (roleOf E B l)) := by unfold valuesF; split <;> form_names
  unfold legAtF; split <;> form_names
open Change in
theorem names_legs (E : Setting) : ∀ (ls : List Join.Leg) (B : List Nat), Names K (legsAtF E B ls)
  | [], _ => .prim (k _ (by decide +kernel))
  | l :: ls, B => by
    have a := names_legs E ls (JoinForm.nextB B l); have b := names_legAt k ka kh E B l
    unfold legsAtF op; form_names
open Change in
theorem names_join (E : Setting) (q : Join.JRule) : Names K (Change.joinF E q) := by
  unfold Change.joinF; split
  · exact .const
  · rename_i l ls _
    have a := names_legs k ka kh E ls (JoinForm.nextB [] l)
    have b := names_leg k (names_rows k) [] l
    show Names K (match q.out.mapM (JoinForm.outF (JoinForm.legsB (JoinForm.nextB [] l) ls)) with | none => _ | some fs => _)
    split
    · exact .const
    · rename_i fs h
      have c := names_outs k h
      have d := names_pass k (JoinForm.legsB (JoinForm.nextB [] l) ls) q.cmps
      unfold JoinForm.outRowsF; form_names

/-! ## An aggregate's groups, and how a constraint is told -/

omit ka kh in
theorem names_once : Names K Agg.onceF := names_closed k (by decide +kernel)
omit ka kh in
theorem names_key (n : Nat) : Names K (Agg.keyF n) := names_sels k _ _
omit ka kh in
theorem names_jr (q : Join.JRule) : Names K (JoinForm.compileJR q) := by
  have legs : ∀ (ls : List Join.Leg) (B : List Nat), Names K (JoinForm.legsF B ls) := by
    intro ls
    induction ls with
    | nil => intro B; exact .prim (k _ (by decide +kernel))
    | cons l ls ih => intro B; exact .comp (ih _) (names_leg k (names_rows k) B l)
  have a := legs q.legs []
  have b := names_pass k (JoinForm.legsB [] q.legs) q.cmps
  unfold JoinForm.compileJR; split
  · rename_i fs h
    have c := names_outs k h
    form_names
  · exact .const

omit ka kh in
theorem names_agg (a : Agg.ARule) : Names K (Agg.aggF a) := by
  have fold := names_fold k a.op
  have key := names_key k a.nkey
  have once := names_once k
  have rows : Names K (Agg.aRowsF a) := .comp once (.comp (.alpha (.prim (k _ (by decide +kernel)))) (names_jr k a.jr))
  have place : Names K (Agg.placeF a) := .listF (fun f hf => by
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact .comp .sel .sel
    · rcases List.mem_cons.mp h with rfl | h
      · exact .sel
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact .comp .sel .sel) (k _ (by decide +kernel))
  have fold : Names K a.fold := fold
  have fits : Names K Agg.fitsF := names_closed k (by decide +kernel)
  have inputs : Names K (Agg.inputsF a) := names_sels k _ _
  unfold Agg.aggF; split
  · unfold Agg.calcF Agg.rowF; form_names
  · unfold Agg.groupsF Agg.factKF Agg.factF Agg.keyedRowsF Agg.keyRowF Agg.valsF Agg.valsKF; form_names
open Change in
theorem names_foldF (E : Setting) (a : Agg.ARule) (seed : Join.Leg) : Names K (foldF E a seed) :=
  .comp (names_agg k _) (names_join k ka kh E _)

/-! ## The definitions of an item -/

open Change in
/-- What a part names besides the library and what reads a state. -/
def PartNames (K : String → Prop) : Part → Prop
  | .joins _ only => ∀ o, only = some o → Names K o
  | .given f => Names K f
  | .owes name _ => K name
  | _ => True

open Change in
theorem names_part (E : Setting) (p : Part) (h : PartNames K p) : Names K (p.form E) := by
  cases p with
  | joins q only =>
    have j := names_join k ka kh E q
    cases only with
    | none => exact j
    | some o => exact .comp (h o rfl) j
  | groups a head => have f := names_foldF k ka kh E a head; unfold Part.form; form_names
  | given f => exact h
  | owes name p => have n : Names K (.prim name) := .prim h; unfold Part.form; form_names
  | lacks h' k' j => have a := names_at k ka kh k' (some j); unfold Part.form; form_names

omit k ka kh in
open Change in
theorem names_stages (kc : K "concat") (ke : K "eq") : ∀ xs : List (Nat × List Form), (∀ x ∈ xs, ∀ f ∈ x.2, Names K f) → Names K (stagesF xs)
  | [], _ => .const
  | (n, fs) :: xs, h => .cond (.comp (.prim ke) (.pair (.comp .sel .sel) .const))
      (.comp (.catF (h _ List.mem_cons_self) kc) (.pair .sel (.comp .sel .sel))) (names_stages kc ke xs fun x hx => h x (List.mem_cons_of_mem _ hx))

open Change Made in
theorem names_staged (name : String) (E : Setting) (ps : List (Nat × Part)) (h : ∀ p ∈ ps, PartNames K p.2) : Names K ((stagedSaid name E ps).means ()) := by
  refine names_stages (k _ (by decide +kernel)) (k _ (by decide +kernel)) _ fun x hx f hf => ?_
  obtain ⟨⟨n, qs⟩, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hf
  exact names_part k ka kh E q (byStage_all h _ hq q hq')

open Change in
theorem names_why (E : Setting) (text : String) (r : Join.JRule) : Names K (whyF E text r) := by
  cases hq : (heldR r).legs with
  | nil => simp only [whyF, hq]; exact .const
  | cons l ls =>
    have a := names_legs k ka kh E ls (JoinForm.nextB [] l)
    have b := names_leg k (names_rows k) [] l
    have c := names_pass k (JoinForm.legsB (JoinForm.nextB [] l) ls) (heldR r).cmps
    have fact : ∀ {f : Form} {ft : String} {as : List Join.Arg}, (as.mapM (JoinForm.outF (JoinForm.legsB (JoinForm.nextB [] l) ls))).map
        (fun fs => listF (.const (.a ft) :: fs)) = some f → Names K f := fun e => by
      obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp e
      exact .listF (List.forall_mem_cons.mpr ⟨.const, names_outs k hfs⟩) (k _ (by decide +kernel))
    simp only [whyF, hq]
    split
    · rename_i h' ps hh hps
      have d := fact hh
      have e : Names K (listF ps) := .listF (fun f hf => by obtain ⟨_, _, e⟩ := of_mapM hps f hf; exact fact e) (k _ (by decide +kernel))
      form_names
    · exact .const

open Change in
theorem names_told (E : Setting) (h : String) (c : Check) (ht : Names K c.tell) : Names K (c.toldF E h) := by
  have held : ∀ rs : List Join.JRule, Names K (Core.catF (rs.map fun r => Change.joinF E (heldR { r with head := h }))) := fun rs =>
    .catF (fun f hf => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact names_join k ka kh E _) (k _ (by decide +kernel))
  have a := held c.rules; have b := held c.covered
  unfold Check.toldF; split <;> split <;> form_names

open Change in
theorem names_owes (o : Owed) : Names K o.owesF := .catF (fun f hf => by
  obtain ⟨⟨h, n, k', j⟩, _, rfl⟩ := List.mem_map.mp hf
  have := names_at k ka kh k' (some j); form_names) (k _ (by decide +kernel))
open Change in
theorem names_plays (o : Owed) : Names K o.playsF := by
  have : Names K (Core.catF (o.players.map fun (f, p) => each (.sel (p + 2)) (atF f (some p)))) := .catF (fun f hf => by
    obtain ⟨⟨f', p⟩, _, rfl⟩ := List.mem_map.mp hf
    have := names_at k ka kh f' (some p); form_names) (k _ (by decide +kernel))
  unfold Owed.playsF; form_names
open Change in
theorem names_owed {plays : String} (kp : K plays) (name k' : String) (j : Nat) : Names K (Owed.toldF plays name k' j) := by
  have := names_at k ka kh k' (some j)
  have p : Names K (.prim plays) := .prim kp
  unfold Owed.toldF; form_names

open Change in
/-- What an item names besides. -/
def ItemNames (K : String → Prop) : Item → Prop
  | .cell _ _ said denied again _ _ _ _ _ => (∀ p ∈ said, PartNames K p.2) ∧ (∀ p ∈ denied, PartNames K p.2) ∧ ∀ p ∈ again, PartNames K p
  | .told _ c _ => Names K c.tell
  | .folds .. => True
  | .owed _ plays _ => K plays

open Change Made in
/-- **Every definition of an item names the library, what reads a state, and what its parts do besides.** -/
theorem names_item (i : Item) (h : ItemNames K i) : ∀ d ∈ i.said, Names K (d.means ()) := by
  cases i with
  | cell c k' said denied again why own subjects held asked =>
    intro d hd
    simp only [Item.said, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨rs, _, rfl⟩) | rfl | rfl | rfl | rfl
    · exact names_staged k ka kh _ _ _ h.1
    · exact names_staged k ka kh _ _ _ h.2.1
    · exact .catF (fun f hf => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact names_part k ka kh _ p (h.2.2 p hp)) (k _ (by decide +kernel))
    · exact .comp (.prim (k _ (by decide +kernel))) (.catF (fun f hf => by
        obtain ⟨⟨r, text⟩, _, rfl⟩ := List.mem_map.mp hf; exact names_why k ka kh _ _ _) (k _ (by decide +kernel)))
    · exact .const
    · cases own with
      | none => exact .const
      | some n => exact .comp (.alpha (.pair .const (.prim (k _ (by decide +kernel))))) .sel
    · exact .comp (.prim (k _ (by decide +kernel))) (.catF (fun f hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact .comp (.alpha .sel) .sel) (k _ (by decide +kernel)))
    · have a := names_at k ka kh k' (some held)
      show Names K (heldSaid k' held)
      unfold heldSaid Made.playersOf; form_names
  | told h' c asked => intro d hd; obtain rfl := List.mem_singleton.mp hd; exact names_told k ka kh _ _ _ h
  | folds name a seed asked => intro d hd; obtain rfl := List.mem_singleton.mp hd; exact names_foldF k ka kh _ _ _
  | owed owes plays o =>
    intro d hd
    simp only [Item.said, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with (rfl | rfl) | ⟨r, _, rfl⟩
    · exact names_owes k ka kh o
    · exact names_plays k ka kh o
    · exact names_owed k ka kh h _ _ _

end
end Core.Reach
