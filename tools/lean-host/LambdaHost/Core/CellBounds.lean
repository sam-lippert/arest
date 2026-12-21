import LambdaHost.Core.Serve

/-! Bounds on the database requests of the signed read. We cut the
generated form at its registered reads. The rest of the calculation is
pure. The cardinality of each returned population is a separate input
to the bound, as a role need not be unique. -/
namespace Core.Serve

/-- Maximum number of logical probes by loadCellsF. "support" counts
facts loaded by the other relations and "literalRows" counts facts
returned by all fixed reverse lookups together. -/
def cellQueryBound (s : CellScope) (requested changed support literalRows : Nat) : Nat :=
  requested + s.literals.length + s.bound.length *
    (s.endpoints.length * changed + s.supports.length * support + s.bound.length * literalRows)

namespace CellRead

abbrev Role := String × Nat

def playerForm (rs : List Role) : Form :=
  catF (rs.map fun (k, i) => .comp (.alpha (.sel (i + 1))) (typeF k))

def player (r : Role) (f : Fact) : Obj :=
  ((Fact.obj f).seq?.getD [])[r.2]?.getD (.q [])

def players (rs : List Role) (P : List Fact) : List Obj :=
  rs.flatMap fun r => (sliceOf P r.1).map (player r)

/-- The lookup positions include the leading fact-type tag at index zero. -/
def Valid (rs : List Role) (P : List Fact) : Prop :=
  ∀ r ∈ rs, ∀ f ∈ sliceOf P r.1, 0 < r.2 ∧ r.2 ≤ f.2.length

theorem players_length (rs : List Role) (P : List Fact) :
    (players rs P).length ≤ rs.length * P.length := by
  induction rs with
  | nil => simp [players]
  | cons r rs ih =>
    rw [players, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, Nat.add_comm (rs.length * P.length)]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

theorem playerForm_correct (rs : List Role) (P : List Fact) (h : Valid rs P) :
    evF (playerForm rs) (popObj P) = some (.q (players rs P)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hi := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have one : evF (.alpha (.sel (r.2+1))) (popObj (sliceOf P r.1)) =
        some (.q ((sliceOf P r.1).map (player r))) := by
      rw [popObj, evF_alpha, List.mapM_map, mapM_some _ (player r)]
      · rfl
      intro f hf
      have ⟨hpos, he⟩ := h r (by simp) f hf
      have hb : r.2 < (Obj.a f.1 :: f.2.map Obj.a).length := by simp; omega
      simp only [Function.comp_apply, player, evF_sel, Fact.obj, Obj.seq?, Option.getD_some,
        Nat.add_sub_cancel, List.getElem?_eq_getElem hb]
    unfold playerForm at hi ⊢
    rw [List.map_cons, catF, evF_comp, evF_pair, evF_comp, typeF_correct, Option.bind_some, one,
      Option.bind_some, hi, Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    rfl

def roleObj (r : Role) : Obj := .q [.a r.1, .n r.2]

def selectedF (s : CellScope) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member")
    (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair (.const (.q (s.bound.map roleObj))) (.sel 2))))

def selected (s : CellScope) (ns : List String) := s.bound.filter fun r => ns.contains r.1

def input (db : Obj) (ns : List String) (C D : List Fact) :=
  Obj.q [db, atoms ns, popObj C, popObj D]

theorem selectedF_correct (s : CellScope) (db : Obj) (ns : List String) (C D : List Fact) :
    evF (selectedF s) (input db ns C D) = some (.q ((selected s ns).map roleObj)) := by
  let f := fun r => Obj.q [roleObj r, atoms ns]
  let pred := Form.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))
  have hp (r : Role) : evF pred (f r) = some (tv (ns.contains r.1)) := by
    change prim "member" (.q [.a r.1, atoms ns]) = _
    exact member_atoms _ _
  have h : evF (.filter pred) (.q (s.bound.map f)) = some (.q ((selected s ns).map f)) := by
    rw [evF_filter]
    · rw [List.filter_map]
      congr 3
      apply List.filter_congr
      intro x _
      change holds (evF pred (f x)) = _
      rw [hp, holds_tv]
    · intro o ho
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
      rw [hp]
      rfl
  unfold selectedF
  rw [evF_comp, evF_comp, evF_comp, evF_pair, evF_const, Option.bind_some]
  change ((prim "distr" (.q [.q (s.bound.map roleObj), atoms ns])).bind (evF (.filter pred))).bind _ = _
  rw [prim_distr, List.map_map, Option.bind_some]
  change (evF (.filter pred) (.q (s.bound.map f))).bind _ = _
  rw [h, Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some (evF (.sel 1) ∘ f) roleObj _ (fun _ _ => rfl)]
  rfl

def cross (roles ids : List Obj) : List Obj :=
  roles.flatMap fun r => ids.map fun x => Obj.q [r, x]

def crossF (ids : Form) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.prim "distl"))
    (.comp (.prim "distr") (.pair (.sel 2) ids)))

theorem cross_length (roles ids : List Obj) : (cross roles ids).length = roles.length * ids.length := by
  induction roles with
  | nil => simp [cross]
  | cons r rs ih => simp [cross] at ih ⊢; rw [ih, Nat.succ_mul, Nat.add_comm]

theorem crossF_correct {xs : Obj} {roles ids : List Obj} {g : Form}
    (hr : evF (.sel 2) xs = some (.q roles)) (hi : evF g xs = some (.q ids)) :
    evF (crossF g) xs = some (.q (cross roles ids)) := by
  let one := fun r => ids.map fun x => Obj.q [r, x]
  rw [crossF, evF_comp, evF_comp, evF_comp, evF_pair, hr, Option.bind_some, hi, Option.bind_some,
    Option.bind_some, evF_prim, prim_distr, Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some (evF (.prim "distl") ∘ fun y => Obj.q [y, .q ids]) (Obj.q ∘ one) _ (fun r _ => prim_distl r ids),
    Option.map_some, Option.bind_some, evF_prim]
  simpa only [List.map_map, cross, List.flatMap_def] using prim_concat (roles.map one)

/-- Open the two database replies at the boundary where their sizes
are known. Both the logical and the packed read use this preparation. -/
def prepareF (s : CellScope) (rest : Form) :=
  listF [.sel 1, selectedF s, .comp (playerForm s.endpoints) (.sel 3), rest, .comp typeFactsF (.sel 2)]

def idsF (s : CellScope) (literal : Form) : Form :=
  .comp (.prim "dedup") (catF [.sel 3, .comp (playerForm s.supports) (.sel 4),
    .comp (playerForm s.bound) literal])

def packedF (g : Form) := listF [.sel 1, .sel 2, g]

def literalObj (l : CellScope.Literal) : Obj :=
  let (k, i, x) := l
  .q [.q [.a k, .n i], .a x]

def fixed (s : CellScope) (ns : List String) := (s.needed ns).map literalObj

private theorem fixedProbes_aux (s : CellScope) (ns : List String) (ls : List CellScope.Literal) :
    evF (fixedProbesF s ls) (popObj (typeFacts ns)) =
      some (.q ((ls.filter fun l => touch (s.owners l) ns).map literalObj)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h : evF (anyOfF (s.owners l)) (popObj (typeFacts ns)) =
        some (tv (touch (s.owners l) ns)) := by
      rw [anyOfF_correct, typeFacts, List.any_map]
      rfl
    unfold fixedProbesF at ih ⊢
    rw [List.map_cons, catF, evF_comp, evF_pair, Compare.evF_cond_tv h]
    cases ht : touch (s.owners l) ns <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, evF_const, Option.bind_some, ih, evF_prim,
        prim_concat2, List.filter_cons, ht, List.map_cons, List.cons_append, List.nil_append] <;> rfl

theorem fixedProbes_correct (s : CellScope) (ns : List String) :
    evF (fixedProbesF s s.literals) (popObj (typeFacts ns)) = some (.q (fixed s ns)) :=
  fixedProbes_aux s ns s.literals

theorem mem_needed (s : CellScope) (ns : List String) (l : CellScope.Literal) :
    l ∈ s.needed ns ↔ l ∈ s.literals ∧ ∃ k ∈ ns, k ∈ s.owners l := by
  rw [CellScope.needed, List.mem_filter, touch_iff]

theorem fixed_le (s : CellScope) (ns : List String) : (fixed s ns).length ≤ s.literals.length := by
  rw [fixed, List.length_map]
  exact List.length_filter_le _ _

def restNamesF (s : CellScope) : Form :=
  .comp diffF (.pair (.sel 2) (.const (atoms (s.bound.map Prod.fst))))

def broad (s : CellScope) (p : Repair) :=
  p.impact.filterMap fun (k, hs) => if touch s.wider hs then some k else none

def wide (s : CellScope) (p : Repair) (C D : List Fact) :=
  s.bound.isEmpty || D.any (fun f => s.onDrop.contains f.1) || C.any (fun f => (broad s p).contains f.1)

def gateF (s : CellScope) (p : Repair) (full localRead : Form) :=
  if s.bound.isEmpty then full else
  Form.cond (.comp (anyOfF s.onDrop) (.sel 4)) full
    (.cond (.comp (anyOfF (broad s p)) (.sel 3)) full localRead)

def cellsF (s : CellScope) (p : Repair) (full rest literal : Form) (use : Form → Form) :=
  gateF s p full (.comp (use (idsF s literal)) (prepareF s rest))

/-- Literal lookups are scalar. The final lookup passes the selected
roles and distinct players separately, without constructing their product. -/
def loader (s : CellScope) (p : Repair) : Form :=
    cellsF s p
      (.comp loadFactsF (.pair (.sel 1) (.sel 2)))
      (.comp loadFactsF (.pair (.sel 1) (restNamesF s)))
      (.comp (.prim "app:roles") (.pair (.sel 1) (.comp (fixedProbesF s s.literals) (.sel 5))))
      (fun g => .comp (.prim "concat") (.pair (.sel 4) (boundRowsF g)))

theorem emitted (s : CellScope) (p : Repair) : loadCellsF s p = loader s p := rfl

theorem gateF_correct (s : CellScope) (p : Repair) (db : Obj) (ns : List String)
    (C D : List Fact) (a b : Form) :
    evF (gateF s p a b) (input db ns C D) =
      evF (if wide s p C D then a else b) (input db ns C D) := by
  have hd : evF (.comp (anyOfF s.onDrop) (.sel 4)) (input db ns C D) =
      some (tv (D.any fun x => s.onDrop.contains x.1)) := anyOfF_correct _ _
  have hc : evF (.comp (anyOfF (broad s p)) (.sel 3)) (input db ns C D) =
      some (tv (C.any fun x => (broad s p).contains x.1)) := anyOfF_correct _ _
  unfold gateF wide
  split
  · simp_all only [Bool.true_or, ite_true]
  · rw [Compare.evF_cond_tv hd]
    cases h : D.any (fun x => s.onDrop.contains x.1)
    · simp_all only [Bool.false_or, Bool.false_eq_true, ite_false]
      rw [Compare.evF_cond_tv hc]
      split <;> rfl
    · simp_all only [Bool.false_or, Bool.true_or, ite_true]

def ids (s : CellScope) (C P L : List Fact) :=
  dedupL (players s.endpoints C ++ (players s.supports P ++ players s.bound L))

def requests (s : CellScope) (ns : List String) (C P L : List Fact) :=
  cross ((selected s ns).map roleObj) (ids s C P L)

private theorem prepared (s : CellScope) (db : Obj) (ns : List String)
    (C D P L : List Fact) (he : Valid s.endpoints C) (hs : Valid s.supports P)
    (hl : Valid s.bound L) :
    ∃ y, evF (prepareF s (.const (popObj P))) (input db ns C D) = some y ∧
      evF (.sel 1) y = some db ∧ evF (.sel 2) y = some (.q ((selected s ns).map roleObj)) ∧
      evF (idsF s (.const (popObj L))) y = some (.q (ids s C P L)) := by
  let y := Obj.q [db, .q ((selected s ns).map roleObj), .q (players s.endpoints C), popObj P,
    popObj (typeFacts ns)]
  have hy : evF (prepareF s (.const (popObj P))) (input db ns C D) = some y := by
    have h : evF (.comp (playerForm s.endpoints) (.sel 3)) (input db ns C D) =
        some (.q (players s.endpoints C)) := playerForm_correct _ _ he
    rw [prepareF, evF_listF]
    have ht : evF (.comp typeFactsF (.sel 2)) (input db ns C D) =
        some (popObj (typeFacts ns)) := typeFactsF_correct ns
    simp only [List.mapM_cons, selectedF_correct, h, ht]
    rfl
  have hi : evF (.comp (.prim "dedup") (catF [.sel 3, .comp (playerForm s.supports) (.sel 4),
      .comp (playerForm s.bound) (.const (popObj L))])) y = some (.q (ids s C P L)) := by
    have yp : evF (.sel 4) y = some (popObj P) := rfl
    have ye : evF (.sel 3) y = some (.q (players s.endpoints C)) := rfl
    simp only [catF, evF_comp, evF_pair, evF_const, ye, yp, Option.bind_some, playerForm_correct _ _ hs,
      playerForm_correct _ _ hl, evF_prim, prim_concat2, List.append_nil, prim_dedup]
    rfl
  exact ⟨y, hy, rfl, rfl, hi⟩

/-- Logical requests before packing. The wide branch submits the requested names. -/
theorem requests_correct (s : CellScope) (p : Repair) (db : Obj) (ns : List String)
    (C D P L : List Fact) (he : Valid s.endpoints C) (hs : Valid s.supports P)
    (hl : Valid s.bound L) :
    evF (cellsF s p (.sel 2) (.const (popObj P)) (.const (popObj L)) crossF) (input db ns C D) =
      some (if wide s p C D then atoms ns else .q (requests s ns C P L)) := by
  rw [cellsF, gateF_correct]
  split
  · rfl
  obtain ⟨y, hy, _, hr, hi⟩ := prepared s db ns C D P L he hs hl
  rw [evF_comp, hy, Option.bind_some]
  exact crossF_correct hr hi

theorem requests_size (s : CellScope) (ns : List String) (C P L : List Fact) :
    (requests s ns C P L).length =
      (selected s ns).length * (ids s C P L).length := by
  rw [requests, cross_length, List.length_map]

/-- Each probe binds a requested role and a specific player
from the changed rows or from the reverse witnesses. -/
theorem mem_requests (s : CellScope) (ns : List String) (C P L : List Fact) (o : Obj) :
    o ∈ requests s ns C P L ↔
      ∃ r ∈ s.bound, ns.contains r.1 = true ∧
        ∃ x, (x ∈ players s.endpoints C ∨ x ∈ players s.supports P ∨ x ∈ players s.bound L) ∧
          Obj.q [roleObj r, x] = o := by
  simp only [requests, cross, List.mem_flatMap, List.mem_map, selected, List.mem_filter,
    ids, mem_dedupL, List.mem_append]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, hn⟩, rfl⟩, x, hx, h⟩
    exact ⟨r, hr, hn, x, hx, h⟩
  · rintro ⟨r, hr, hn, x, hx, h⟩
    exact ⟨roleObj r, ⟨r, ⟨hr, hn⟩, rfl⟩, x, hx, h⟩

theorem requests_bound (s : CellScope) (ns : List String) (C P L : List Fact) :
    (requests s ns C P L).length ≤ s.bound.length *
      (s.endpoints.length * C.length + s.supports.length * P.length + s.bound.length * L.length) := by
  rw [requests_size]
  apply Nat.mul_le_mul (List.length_filter_le _ _)
  refine Nat.le_trans (dedupL_length_le _) ?_
  rw [List.length_append, List.length_append, Nat.add_assoc]
  exact Nat.add_le_add (players_length _ _) (Nat.add_le_add (players_length _ _) (players_length _ _))

theorem filter_project_length (i : Nat) (pred : Form) (xs ys : List Obj)
    (h : evF (.comp (.alpha (.sel i)) (.filter pred)) (.q xs) = some (.q ys)) :
    ys.length ≤ xs.length := by
  rw [evF_comp, evF_filter_def] at h
  cases hn : xs.mapM (evF pred) with
  | none => simp [hn] at h
  | some flags =>
    rw [hn, Option.map_some, Option.bind_some, evF_alpha] at h
    let keep := ((xs.zip flags).filter fun yb => holds (some yb.2)).map (·.1)
    change (keep.mapM (evF (.sel i))).map Obj.q = some (.q ys) at h
    cases hm : keep.mapM (evF (.sel i)) with
    | none => simp [hm] at h
    | some out =>
      rw [hm, Option.map_some] at h
      injection h with h
      injection h with h
      subst out
      rw [← mapM_length _ _ _ hm, List.length_map]
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_zip]
      exact Nat.min_le_left _ _

/-- A successful set difference never requests more whole relations
than the list presented to it. This does not assume an index shape. -/
theorem rest_length (s : CellScope) (db : Obj) (ns : List String) (C D : List Fact) (out : List Obj)
    (h : evF (restNamesF s) (input db ns C D) = some (.q out)) :
    out.length ≤ ns.length := by
  let k := Form.comp (.prim "theta:keyed")
    (.pair (.const (.n 1)) (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.sel 2)))
  let x := Obj.q [atoms ns, atoms (s.bound.map Prod.fst)]
  let test := Form.comp (.prim "not") (.prim "theta:has_key")
  change ((((evF k x).bind (fun v => some (Obj.q [atoms ns, v]))).bind (evF (.prim "distr"))).bind
    (evF (.filter test))).bind (evF (.alpha (.sel 1))) = some (.q out) at h
  cases hk : evF k x with
  | none => simp [hk] at h
  | some v =>
    rw [hk, Option.bind_some, Option.bind_some, evF_prim, atoms, prim_distr, Option.bind_some] at h
    simpa only [List.length_map] using filter_project_length 1 test ((ns.map Obj.a).map fun n => Obj.q [n, v]) out h

/-- A wide read skips both earlier lookups. A scoped read first
requests whole relations and fixed reverse witnesses, then each
selected role for each distinct player. A relation without a mapped
statement may result in no query, hence this counts requests. -/
def count (s : CellScope) (p : Repair) (ns : List String) (C D : List Fact) (other last : List Obj) : Nat :=
  if wide s p C D then last.length else other.length + (fixed s ns).length + last.length

/-- Successful execution of the pure pieces of the emitted loader,
with the replies P and L supplied by the database. No assumption
about the skipped partial projections is needed on fallback. -/
structure Read (s : CellScope) (p : Repair) (db : Obj) (ns : List String)
    (C D P L : List Fact) (other last : List Obj) : Prop where
  unbound : wide s p C D = false →
    evF (restNamesF s) (input db ns C D) = some (.q other)
  valid : wide s p C D = false →
    Valid s.endpoints C ∧ Valid s.supports P ∧ Valid s.bound L
  final : evF (cellsF s p (.sel 2) (.const (popObj P)) (.const (popObj L)) crossF)
    (input db ns C D) = some (.q last)

variable {s : CellScope} {p : Repair} {db : Obj} {ns : List String}
  {C D P L : List Fact} {other last : List Obj}

theorem Read.wide_count (r : Read s p db ns C D P L other last) (h : wide s p C D = true) :
    count s p ns C D other last = ns.length := by
  have v := r.final
  rw [cellsF, gateF_correct, ite_eq_left h] at v
  change some (Obj.q (ns.map Obj.a)) = some (.q last) at v
  injection v with v
  injection v with v
  rw [count, ite_eq_left h, ← v, List.length_map]

theorem Read.bound_requests (r : Read s p db ns C D P L other last) (h : wide s p C D = false) :
    last = requests s ns C P L := by
  obtain ⟨he, hs, hl⟩ := r.valid h
  have v := r.final
  rw [requests_correct _ _ _ _ _ _ _ _ he hs hl, h, ite_eq_right (by decide)] at v
  exact (Obj.q.inj (Option.some.inj v)).symm

/-- One parameter per statement, a scalar for a singleton or an array
for several players. Keep its contents here before serialization. -/
def roleBatches (roles xs : List Obj) : List (Obj × List Obj) :=
  if xs.isEmpty then [] else roles.map fun role => (role, xs)

def expand (bs : List (Obj × List Obj)) : List Obj :=
  bs.flatMap fun (role, xs) => xs.map fun x => Obj.q [role, x]

/-- Count statement requests, independently of the number of player
values in each parameter. This does not bound rows or SQL execution time. -/
def sqlRequests (s : CellScope) (p : Repair) (ns : List String)
    (C D P L : List Fact) (other : List Obj) : Nat :=
  if wide s p C D then ns.length else
    other.length + (fixed s ns).length +
      (roleBatches ((selected s ns).map roleObj) (ids s C P L)).length

structure Packed : Prop where
  emitted : ∀ g, boundRowsF g = .comp (.prim "app:roleSets") (packedF g)
  inputRows : ∀ s p db ns C D P L other last, Read s p db ns C D P L other last →
    wide s p C D = false →
    evF (cellsF s p (.sel 2) (.const (popObj P)) (.const (popObj L)) packedF)
      (input db ns C D) = some (.q [db, .q ((selected s ns).map roleObj), .q (ids s C P L)]) ∧
    expand (roleBatches ((selected s ns).map roleObj) (ids s C P L)) = last
  calls : ∀ roles xs, (roleBatches roles xs).length = if xs.isEmpty then 0 else roles.length
  total : ∀ s p db ns C D P L other last, Read s p db ns C D P L other last →
    sqlRequests s p ns C D P L other ≤ ns.length + s.literals.length + (selected s ns).length

theorem packed : Packed := by
  have calls (roles xs : List Obj) :
      (roleBatches roles xs).length = if xs.isEmpty then 0 else roles.length := by
    cases xs <;> simp [roleBatches]
  refine ⟨fun _ => rfl, ?_, calls, ?_⟩
  · intro s p db ns C D P L other last r h
    obtain ⟨he, hs, hl⟩ := r.valid h
    obtain ⟨y, hy, hd, hr, hi⟩ := prepared s db ns C D P L he hs hl
    constructor
    · rw [cellsF, gateF_correct, ite_eq_right (by simp [h]), evF_comp, hy, Option.bind_some,
        packedF, evF_listF]
      simp only [List.mapM_cons, hd, hr, hi]
      rfl
    · rw [r.bound_requests h, requests]
      cases ids s C P L <;> simp [roleBatches, expand, cross, List.flatMap_map, Function.comp_def]
  · intro s p db ns C D P L other last r
    unfold sqlRequests
    cases h : wide s p C D with
    | true => rw [ite_eq_left rfl]; omega
    | false =>
      rw [ite_eq_right (by decide), calls, List.length_map]
      exact Nat.add_le_add (Nat.add_le_add (rest_length _ _ _ _ _ _ (r.unbound h)) (fixed_le s ns))
        (by split <;> simp)

theorem Read.query_bound (r : Read s p db ns C D P L other last) :
    count s p ns C D other last ≤ cellQueryBound s ns.length C.length P.length L.length := by
  cases h : wide s p C D with
  | true =>
    rw [r.wide_count h, cellQueryBound]
    omega
  | false =>
    rw [count, h, ite_eq_right (by decide), r.bound_requests h]
    exact Nat.add_le_add (Nat.add_le_add (rest_length _ _ _ _ _ _ (r.unbound h)) (fixed_le s ns))
      (requests_bound _ _ _ _ _)

/-- The compiler can use fixed capacities in place of observed
reply sizes. Table and per-role fanout limits must come from the
deployment or the schema. No bound on storage latency is assumed. -/
def staticBound (s : CellScope) (names edits tableRows roleRows : Nat) : Nat :=
  cellQueryBound s names edits (names * tableRows) (s.literals.length * roleRows)

theorem Read.static_bound (r : Read s p db ns C D P L other last)
    {names edits tableRows roleRows : Nat}
    (hn : ns.length ≤ names) (he : C.length ≤ edits)
    (hp : wide s p C D = false → P.length ≤ other.length * tableRows)
    (hl : wide s p C D = false → L.length ≤ (fixed s ns).length * roleRows) :
    count s p ns C D other last ≤ staticBound s names edits tableRows roleRows := by
  cases h : wide s p C D with
  | true =>
    rw [r.wide_count h, staticBound, cellQueryBound]
    omega
  | false =>
    have ot := Nat.le_trans (rest_length _ _ _ _ _ _ (r.unbound h)) hn
    have lt := Nat.le_trans (hl h) (Nat.mul_le_mul_right _ (fixed_le s ns))
    refine Nat.le_trans r.query_bound ?_
    unfold staticBound cellQueryBound
    exact Nat.add_le_add (Nat.add_le_add_right hn _) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ he)
        (Nat.mul_le_mul_left _ (Nat.le_trans (hp h) (Nat.mul_le_mul_right _ ot)))) (Nat.mul_le_mul_left _ lt)))

/-- One reply per requested statement. A missing table plan yields an
empty reply. The role reader concatenates replies and deduplicates. -/
theorem batch_length (batches : List (List Obj)) (cap : Nat)
    (h : ∀ xs ∈ batches, xs.length ≤ cap) :
    batches.flatten.length ≤ batches.length * cap := by
  induction batches with
  | nil => simp
  | cons xs bs ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ cap]
    exact Nat.add_le_add (h xs (by simp)) (ih fun ys hy => h ys (List.mem_cons_of_mem _ hy))

def collectF : Form := .comp (.prim "dedup") (.prim "concat")

/-- One application of the role reader's query form per request. -/
def roleRowF (ix : Obj) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let query := Form.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair role (.const ix))))
  let rows := Form.comp (.prim "sqlite:query")
    (listF [.sel 1, query, listF [.comp (.sel 2) (.sel 2)]])
  .comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.comp (.sel 1) role) rows))

def roleReader (ix : Obj) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (roleRowF ix)) (.prim "distl")))

theorem readRoles_emitted (ix : Obj) : readRolesF ix = roleReader ix := rfl

theorem collect_bound (batches : List (List Obj)) (cap : Nat)
    (h : ∀ xs ∈ batches, xs.length ≤ cap) (ys : List Obj)
    (ok : evF collectF (.q (batches.map Obj.q)) = some (.q ys)) :
    ys.length ≤ batches.length * cap := by
  rw [collectF, evF_comp, evF_prim, prim_concat, Option.bind_some, evF_prim, prim_dedup] at ok
  rw [← Obj.q.inj (Option.some.inj ok)]
  exact Nat.le_trans (dedupL_length_le _) (batch_length _ _ h)

/-- Capacity result for the signed read from individual statement caps.
The table replies contain facts in primary role order. The literal
replies are the tagged facts just before collection in readRolesF. -/
theorem Read.batch_bound (r : Read s p db ns C D P L other last)
    {names edits tableRows roleRows : Nat}
    (hn : ns.length ≤ names) (he : C.length ≤ edits)
    (tables : wide s p C D = false → ∃ bs : List (List Obj),
      bs.length = other.length ∧ (∀ xs ∈ bs, xs.length ≤ tableRows) ∧ bs.flatten = P.map Fact.obj)
    (roles : wide s p C D = false → ∃ bs : List (List Obj),
      bs.length = (fixed s ns).length ∧ (∀ xs ∈ bs, xs.length ≤ roleRows) ∧
        evF collectF (.q (bs.map Obj.q)) = some (popObj L)) :
    count s p ns C D other last ≤ staticBound s names edits tableRows roleRows := by
  refine r.static_bound hn he (fun h => ?_) (fun h => ?_)
  · obtain ⟨bs, n, bound, out⟩ := tables h
    simpa only [out, List.length_map, n] using batch_length _ _ bound
  · obtain ⟨bs, n, bound, out⟩ := roles h
    simpa only [List.length_map, n] using collect_bound _ _ bound (L.map Fact.obj) out
end CellRead
end Core.Serve
