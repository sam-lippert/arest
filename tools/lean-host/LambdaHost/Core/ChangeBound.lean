import LambdaHost.Core.ChangeWhole
import LambdaHost.Core.CostLayers

/-! # How many steps a write takes to find what follows it

What a loop of a write holds in a round is facts that the change can reach, each list of them as few as it may have, and
the state of the database. So it holds no more than a number that the longest fact, how many can be reached and the name of
the store give, and with it the steps of each loop and of the whole are bounded. The store comes in by nothing but the
facts that its driver answers of what is asked. -/
namespace Core.Change
open Mu Algebra JoinForm Reach

/-! ## What the loops hold -/

theorem mass_popObj {u : Nat} {L : List Fact} (h : ∀ f ∈ L, mass f.obj ≤ u) : mass (popObj L) ≤ 1 + L.length * u := by
  have := massL_le (k := u) (xs := L.map Fact.obj) fun x hx => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact h f hf
  rw [List.length_map] at this
  rw [popObj, mass_q]; omega

theorem mass_type (f : Fact) : 1 + f.1.length ≤ mass f.obj := by
  rw [Fact.obj, mass_q, massL, mass]; omega

/-- The facts by their types hold as much as the facts, so many times over. -/
theorem mass_indexO {u : Nat} {L : List Fact} (h : ∀ f ∈ L, mass f.obj ≤ u) : mass (indexO L) ≤ 50 + 126 * (L.length * (u + 1)) := by
  unfold indexO
  split
  · simp only [mass, massL]; omega
  · rw [Sql.keyed]
    cases hk : keyedP (.q [.n 1, .q ((typeRuns L).map fun r => .q (.a (typeOf r) :: [popObj r]))]) with
    | none => simp only [Option.getD_none, mass, massL]; omega
    | some ix =>
      rw [Option.getD_some]
      have h1 := keyed_mass hk
      have all : ∀ rs : List (List Fact), (∀ r ∈ rs, r ≠ [] ∧ ∀ f ∈ r, mass f.obj ≤ u) →
          massL (rs.map fun r => .q (.a (typeOf r) :: [popObj r])) ≤ rs.length * (u + 3) + rs.flatten.length * u := by
        intro rs
        induction rs with
        | nil => intro _; simp [massL]
        | cons r rs ih =>
          intro hr
          obtain ⟨⟨ne, le⟩, rest⟩ := List.forall_mem_cons.mp hr
          have i := ih rest
          have p := mass_popObj le
          have t : 1 + (typeOf r).length ≤ u := by
            cases r with
            | nil => exact absurd rfl ne
            | cons f fs => exact Nat.le_trans (mass_type f) (le f List.mem_cons_self)
          rw [List.map_cons, massL, mass_q, massL, massL, massL, mass, List.length_cons, List.flatten_cons, List.length_append, Nat.succ_mul, Nat.add_mul]
          omega
      have runs := all (typeRuns L) fun r hr => by
        have := runsL_ne _ L r hr
        exact ⟨this.1, fun f hf => h f (this.2 f hf)⟩
      have len := runsL_length (fun a b : Fact => a.1 == b.1) L
      rw [show (typeRuns L).flatten = L from runsL_flatten _ L] at runs
      have le : (typeRuns L).length * (u + 3) ≤ L.length * (u + 3) := Nat.mul_le_mul_right _ len
      simp only [Nat.mul_add] at *
      omega

/-- What a state holds at most: of the store its name alone. -/
def stateM (d B u : Nat) : Nat := 110 + d + 320 * (32 * B * (u + 1))

theorem mass_stateO {u B : Nat} {db : Obj} {L G : List Fact} (hL : ∀ f ∈ L, mass f.obj ≤ u) (hG : ∀ f ∈ G, mass f.obj ≤ u)
    (fewL : L.length < 32 * B) (fewG : G.length < 32 * B) : mass (stateO db L G) ≤ stateM (mass db) B u := by
  have a := mass_popObj hL
  have b := mass_popObj hG
  have c := mass_indexO hL
  have d := mass_indexO hG
  have e : L.length * (u + 1) ≤ 32 * B * (u + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt fewL)
  have f : G.length * (u + 1) ≤ 32 * B * (u + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt fewG)
  have g : L.length * u ≤ L.length * (u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ u)
  have h : G.length * u ≤ G.length * (u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ u)
  simp only [stateO, mass_q, massL, stateM]
  omega

/-- What a loop of a level holds at most in a round, at a stage below lim. -/
def roundM (d B u lim : Nat) : Nat := 4 + 2 * (B * u) + lim + stateM d B u

/-- What the loop over the levels holds at most at a turn. -/
def turnM (d B u top : Nat) : Nat := 6 + stateM d B u + 4 * (B * u) + top * (top + 1) + 2 * (B * (u + top + 2))

section
variable {defs : Defs} {reg : Reg} {T : Tariff} {rounds B u : Nat} {db : Obj} {U : List Fact} (hU : ∀ f ∈ U, mass f.obj ≤ u)
include hU

/-- The loops of a level may hold what they come to hold. -/
theorem loops_hold {lim M : Nat} (hM : roundM (mass db) B u lim ≤ M) : Loops (paying defs reg T rounds M) B db U lim := by
  intro acc new s S hs la ln ha hn l1 l2 h1 h2
  show mass _ ≤ M
  have a := mass_popObj fun f hf => hU f (ha f hf)
  have b := mass_popObj fun f hf => hU f (hn f hf)
  have c := mass_stateO (db := db) (fun f hf => hU f (h1 f hf)) (fun f hf => hU f (h2 f hf)) l1 l2
  have d := Nat.mul_le_mul_right u (Nat.le_of_lt la)
  have e := Nat.mul_le_mul_right u (Nat.le_of_lt ln)
  refine Nat.le_trans ?_ hM
  rw [mass_q, massL, massL, massL, massL, massL, mass]
  simp only [roundM]; omega

/-- And what the loop over the levels does. -/
theorem turn_mass {top : Nat} {S : St} (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) (h1 : ∀ f ∈ S.1, f ∈ U) (h2 : ∀ f ∈ S.2, f ∈ U) {x : Obj}
    (h : Turn B top db S U x) : mass x ≤ turnM (mass db) B u top := by
  obtain ⟨L, G, todo, own, rfl, lL, lG, lT, lO, hL, hG, hT, hO⟩ := h
  have a := mass_popObj fun f hf => hU f (hL f hf)
  have b := mass_popObj fun f hf => hU f (hG f hf)
  have c := mass_stateO (db := db) (B := B) (fun f hf => hU f (h1 f hf)) (fun f hf => hU f (h2 f hf)) (by omega) (by omega)
  have d : L.length * u ≤ 2 * (B * u) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right u (Nat.le_of_lt lL)
  have e : G.length * u ≤ 2 * (B * u) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right u (Nat.le_of_lt lG)
  have f := massL_le (k := top + 1) (xs := todo.map .n) fun y hy => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    have := hT m hm
    rw [mass]; omega
  have g := massL_le (k := u + top + 2) (xs := own.map fun p => .q [.n p.1, p.2.obj]) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have h1 := hO p hp
    have h2 := hU _ h1.1
    rw [mass_q, massL, massL, massL, mass]; omega
  rw [List.length_map] at f g
  have f' := Nat.mul_le_mul_right (top + 1) lT
  have g' : own.length * (u + top + 2) ≤ 2 * (B * (u + top + 2)) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt lO)
  rw [mass_q, massL, massL, massL, massL, massL, massL, numsO, ownO, mass_q, mass_q]
  simp only [turnM]; omega

end

/-! ## The steps of the program -/

/-- The steps of the program that finds what follows a write, of so many turns at most, each holding M at most, for an
operand that holds n. -/
def followK (T : Tariff) (apart : List String) (turns M n : Nat) : Nat :=
  1 + cost T (startF apart) n + roundsK T (someAt 4) (nextF apart) turns M + cost T (.pair (.sel 2) (.sel 3)) M

theorem follows_steps {defs : Defs} {reg : Reg} {T : Tariff} (hp : Paid defs T) {rounds M M' : Nat} {apart : List String} {turns : Nat}
    {may : Obj → Prop} {x v : Obj} (h : Goes (paying defs reg T rounds M) apart turns may x v) (hM : ∀ y, may y → mass y ≤ M') :
    ∃ j, j ≤ followK T apart turns M' (mass x) ∧ Steps.Steps defs reg (followV apart) x.toV v.toV j := by
  obtain ⟨u, w, start, ⟨m, hm, r⟩, last⟩ := h
  obtain ⟨a, ha, la, _⟩ := start
  obtain ⟨b, lb, hb⟩ := r.steps hp (fun h => h) (fun h => hM _ h) (test := someAt 4) rfl
  obtain ⟨c, hc, lc, _⟩ := last
  have mw : mass w ≤ M' := hM _ r.last
  have := roundsK_up T (someAt 4) (nextF apart) hm M'
  have := cost_up (.refl T) (.pair (.sel 2) (.sel 3)) mw
  refine ⟨1 + a + b + c, by simp only [followK]; omega, DenK_iff.mp ?_⟩
  have h1 := DenK_iff.mpr ha
  have h2 := DenK_iff.mpr hb
  have h3 := DenK_iff.mpr hc
  rw [show followV apart = form "COMP" [(Form.pair (.sel 2) (.sel 3)).toV, form "WHILE" [(someAt 4).toV, (nextF apart).toV], (startF apart).toV] from rfl,
    form, kC hp.on.baseDefs.base]
  simp only [Steps.compR, h1, h2, h3, Option.bind_some, Option.map_some]
  congr 2
  omega

/-- The program answers so, where it does by the mu's answers. -/
theorem follows_den {defs : Defs} {reg : Reg} (hB : OnBase defs) {rounds : Nat} {apart : List String} {turns : Nat}
    {may : Obj → Prop} {x v : Obj} (h : Goes (answering defs reg rounds) apart turns may x v) :
    Den defs reg (followV apart) x.toV = some v.toV := by
  obtain ⟨u, w, start, ⟨m, _, r⟩, last⟩ := h
  have b := r.den hB (fun h => h) (test := someAt 4) rfl
  rw [show followV apart = form "COMP" [(Form.pair (.sel 2) (.sel 3)).toV, form "WHILE" [(someAt 4).toV, (nextF apart).toV], (startF apart).toV] from rfl,
    form, Den_comp defs reg hB.baseDefs.base.comp]
  simp only [compL, show Den defs reg (startF apart).toV x.toV = some u.toV from start, b, Option.bind_some, Option.bind_eq_bind]
  exact last

/-! ## The whole write -/

/-- What a store answers by its driver to what is asked of it, at a pace: the facts that have one of some values at a role, or
a fact type as a whole. Pl says which of these an app asks: of the fact types as a whole, only those that it reads so, for the
pace bounds what such a one holds too. -/
structure Looked (defs : Defs) (reg : Reg) (P : Reach.Pace) (Pl : String × Option Nat → Prop) (db : Obj) (w : String → Option Nat) (O : Fact → Prop)
    (role : String → Nat → List String → List (List String)) (all : String → List (List String)) : Prop where
  at_ : ∀ {k : String} {j : Nat}, Pl (k, some (j + 1)) → ∀ xs : List String, ∃ n, n ≤ P.steps (mass (.q [db, .a k, .n (j + 1), .q (xs.map .a)])) ∧
    Steps.Steps defs reg (.s "file:at") (Obj.q [db, .a k, .n (j + 1), .q (xs.map .a)]).toV (Obj.q ((role k j xs).map row)).toV n ∧
    mass (.q ((role k j xs).map row)) ≤ P.size (mass (.q [db, .a k, .n (j + 1), .q (xs.map .a)]))
  ofAll : ∀ k, Pl (k, none) → ∃ n, n ≤ P.steps (mass (.q [db, .a k])) ∧
    Steps.Steps defs reg (.s "file:read") (Obj.q [db, .a k]).toV (Obj.q ((all k).map row)).toV n ∧ mass (.q ((all k).map row)) ≤ P.size (mass (.q [db, .a k]))
  heldAt : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs
  held : ∀ k vs, vs ∈ all k ↔ O (k, vs)
  wide : ∀ k vs, O (k, vs) → w k = some vs.length

/-- The definitions of an item that others ask: what the mandatory constraints on a population owe, and who of it plays its
roles. -/
def Item.base : Item → List Made.Said
  | i@(.owed ..) => i.said.take 2
  | _ => []
def Item.rest : Item → List Made.Said
  | i@(.owed ..) => i.said.drop 2
  | i => i.said
theorem Item.base_rest (i : Item) : i.base ++ i.rest = i.said := by
  cases i with
  | owed a b o => exact List.take_append_drop 2 _
  | _ => rfl

/-- A definition with what it takes beside its form as it is written. -/
def counted (more times : String → Nat) (d : Made.Said) : Written := ⟨d.name, d.means (), more d.name, times d.name⟩

/-- The definitions that a write of an app runs, a layer over another: what reads a state, what the mandatory constraints owe,
and what each fact type, constraint and aggregate has besides; and then the loops of a level. -/
def Source.layers (D : Source) (more times : String → Nat) : Layers where
  mids := [[⟨"change:ask", askF, more "change:ask", times "change:ask"⟩, ⟨"change:held", heldF, more "change:held", times "change:held"⟩],
    D.items.flatMap fun i => i.base.map (counted more times), D.items.flatMap fun i => i.rest.map (counted more times)]
  top := [⟨"change:doubt", doubtF (D.apart.map (·.1)), more "change:doubt", times "change:doubt"⟩,
    ⟨"change:gain", gainF (D.apart.map (·.1)), more "change:gain", times "change:gain"⟩]

theorem Source.mem_layers {D : Source} {more times : String → Nat} {i : Item} (hi : i ∈ D.items) {d : Made.Said} (hd : d ∈ i.said) :
    counted more times d ∈ (D.layers more times).mids.flatten := by
  simp only [Source.layers, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  rw [← i.base_rest] at hd
  rcases List.mem_append.mp hd with h | h
  · exact .inr (.inl (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨d, h, rfl⟩⟩))
  · exact .inr (.inr (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨d, h, rfl⟩⟩))

/-- What a round of a level's loop may hold, in an app whose levels are below lim. -/
def Source.heldM (d B u lim : Nat) : Nat := roundM d B u (2 * lim)

/-- The tariff of an app: of a change that reaches fewer than B facts, none of which holds more than u, over a store whose name
holds d and that answers a lookup at a pace. -/
noncomputable def Source.tariff (D : Source) (more times : String → Nat) (P : Reach.Pace) (d B u lim : Nat) : Tariff :=
  library ((D.layers more times).g4 P B (Source.heldM d B u lim))

/-- **The most steps that such a write takes to find what follows it.** -/
noncomputable def Source.stepsK (D : Source) (more times : String → Nat) (P : Reach.Pace) (d B u lim : Nat) : Nat :=
  followK (D.tariff more times P d B u lim) (D.apart.map (·.1)) lim (turnM d B u lim) (turnM d B u lim)

section
variable {defs : Defs} {reg : Reg} (hB : OnBase defs) {D : Source} {more times : String → Nat} (o : (D.layers more times).Ordered)
  (takes : ∀ d ∈ (D.layers more times).mids.flatten, Takes defs reg d.name d.form.toV d.more d.times)
  (loops : ∀ d ∈ (D.layers more times).top, Takes defs reg d.name (form "WHILE" [(someAt 2).toV, d.form.toV]) d.more d.times)

include o in
theorem stored_of {P : Reach.Pace} {rounds M : Nat} {Pl : String × Option Nat → Prop} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
    {role : String → Nat → List String → List (List String)} {all : String → List (List String)} (a : Looked defs reg P Pl db w O role all) :
    Stored (paying defs reg (library ((D.layers more times).g4 P rounds M)) rounds M) Pl db w O role all where
  at_ h xs := by
    obtain ⟨n, le, hs, few⟩ := a.at_ h xs
    refine ⟨n, hs, ?_, ?_⟩
    · rw [cost, (lookup_tariff o (.inl rfl) _).1]; exact le
    · rw [most, (lookup_tariff o (.inl rfl) _).2]; exact few
  ofAll k h := by
    obtain ⟨n, le, hs, few⟩ := a.ofAll k h
    refine ⟨n, hs, ?_, ?_⟩
    · rw [cost, (lookup_tariff o (.inr rfl) _).1]; exact le
    · rw [most, (lookup_tariff o (.inr rfl) _).2]; exact few
  heldAt := a.heldAt
  held := a.held
  wide := a.wide

include hB o takes loops in
/-- **How long a write takes to find what follows it is bounded by the app and by what the change reaches, whatever the store
holds besides.** The program answers the difference between the two models, in no more steps than stepsK, which names the
app, how many facts the change can reach and how much the longest holds, and how much the store answers of a lookup for each
value asked (the pace). How many facts the store holds stands nowhere in it, unless the app reads a fact type as a whole. -/
theorem write_steps (ord : D.Ordered) (ap : D.Apart)
    (wf : ∀ p ∈ D.folds, p.1.WF) {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
    {O E M M0 : Fact → Prop} {F U W : List Fact} {gives : St → Form → List Fact → List Fact} {By : St → Form → Fact → Prop}
    {Pl : String × Option Nat → Prop} {store : Obj} {w : String → Option Nat} {P : Reach.Pace} {B u lim : Nat} (a : Looked defs reg P Pl store w O role all) (hF : ∀ f, f ∈ F ↔ O f)
    (asks : D.Asks Pl) (giv : D.Gives O E M M0 gives By) (closed : D.Closed O U W) (top : B ≤ 2 ^ 52)
    (room : D.Room role all (D.family role all O E F gives) U W B)
    (given : D.Given (paying defs reg (D.tariff more times P (mass store) B u lim) B (Source.heldM (mass store) B u lim)) store gives U B)
    (small : ∀ f ∈ U, mass f.obj ≤ u) (high : ∀ k, D.level k < lim) (limits : lim < 2 ^ 59) {E0 : Fact → Prop} {S : St}
    (before : ∀ x, S.holds O x ↔ M0 x) (old : D.app.Model E0 M0) (new : D.app.Model E M) (hS : ∀ x ∈ S.2, x ∈ U) (hS0 : ∀ x ∈ S.1, x ∈ U)
    (fewU : U.length < B) (fewW : W.length < B) (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) {L G : List Fact} (fewL : L.length < 2 * B)
    (once : G.Nodup) (hL : ∀ x, x ∈ L ↔ E0 x ∧ ¬ E x) (hG : ∀ x, x ∈ G ↔ E x ∧ ¬ E0 x) (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U) :
    ∃ (lost gained : List Fact) (n : Nat), n ≤ D.stepsK more times P (mass store) B u lim ∧
      Steps.Steps defs reg (followV (D.apart.map (·.1))) (Obj.q [stateO store S.1 S.2, popObj L, popObj G]).toV (Obj.q [popObj lost, popObj gained]).toV n ∧
      gained.Nodup ∧ (∀ x, x ∈ lost ↔ M0 x ∧ ¬ M x) ∧ ∀ x, x ∈ gained ↔ M x ∧ ¬ M0 x := by
  have std : ∀ d ∈ (D.layers more times).mids.flatten, (paying defs reg (D.tariff more times P (mass store) B u lim) B (Source.heldM (mass store) B u lim)).Std d.name d.form :=
    fun d hd => mid_std o hd (takes d hd)
  have here : Compiled D (paying defs reg (D.tariff more times P (mass store) B u lim) B (Source.heldM (mass store) B u lim)) := fun i hi d hd =>
    std _ (Source.mem_layers hi hd)
  have loop : ∀ d ∈ (D.layers more times).top, (paying defs reg (D.tariff more times P (mass store) B u lim) B (Source.heldM (mass store) B u lim)).Loop d.name d.form :=
    fun d hd => top_loop o hd (loops d hd)
  obtain ⟨lost, gained, run, nd, h1, h2⟩ := write_finds (layers_steady o hB) here ord ap wf (stored_of o a) hF
    (std _ List.mem_cons_self) (std _ (List.mem_cons_of_mem _ List.mem_cons_self)) asks giv closed top room given
    (loop _ List.mem_cons_self) (loop _ (List.mem_cons_of_mem _ List.mem_cons_self)) (Nat.succ_le_of_lt fewU)
    (loops_hold small (Nat.le_refl _)) high limits before old new hS hS0 fewU fewW fewS fewS' fewL once hL hG hU
  have hp : Paid defs (D.tariff more times P (mass store) B u lim) := ⟨hB, library_fair (layers_fair o)⟩
  obtain ⟨n, le, hs⟩ := follows_steps hp run fun y h => turn_mass small fewS fewS' hS0 hS h
  refine ⟨lost, gained, n, Nat.le_trans le ?_, hs, nd, h1, h2⟩
  have fewG : G.length < 2 * B := by have := len_le once hU.2; omega
  have := turn_mass (db := store) (top := lim) small fewS fewS' hS0 hS ⟨L, G, [], [], rfl, fewL, fewG, Nat.zero_le _, by simp; omega, hU.1, hU.2, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have m : mass (.q [stateO store S.1 S.2, popObj L, popObj G]) ≤ turnM (mass store) B u lim := by
    simp only [mass_q, massL_cons] at this ⊢
    have z : massL [] = 0 := by rw [massL]
    omega
  have := cost_up (.refl (D.tariff more times P (mass store) B u lim)) (startF (D.apart.map (·.1))) m
  simp only [Source.stepsK, followK]; omega

end

end Core.Change
