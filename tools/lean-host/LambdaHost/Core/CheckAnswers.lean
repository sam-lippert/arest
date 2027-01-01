import LambdaHost.Core.ReadCommands
import LambdaHost.Core.Check
/-
WHAT VALIDATE ANSWERS. validate checks the store at rest: each constraint the store violates, by its name, beside its
violations over the facts the store holds, each of them once, in the order the schema lists the constraints
(validateIn_run). A violation of a uniqueness constraint is a pair of rows alike, and is told by the rows. A constraint
that is not violated is not named, so the answer is empty exactly where every constraint holds (checked_nil), and by
newLSpec_valid that is where the facts are valid. The same command over the constraints that only warn is how the
obligations that are not met are told (unmetF).
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-- For each constraint, in the order violLSpec lists them, whether its violations are pairs of rows. -/
def paired (S : CSchema) : List Bool :=
  S.ucs.map (fun _ => true) ++ S.mcs.map (fun _ => false) ++ S.tests.map (fun _ => false) ++
    S.xucs.map (fun _ => true) ++ S.subs.map fun _ => false

def membersO : Obj → List Obj
  | .q xs => xs
  | _ => []

/-- A constraint's violations as they are told. -/
def tellO (pairs : Bool) (V : List Obj) : List Obj := if pairs then dedupL (V.flatMap membersO) else V

/-- The constraints the facts P violate, each by its name with what violates it, once. -/
def checked (S : CSchema) (ns : List String) (P : List Fact) : List (String × List Obj) :=
  let V := newLSpec S (fun _ => true) P []
  ((ns.mapIdx fun i n => (n, tellO ((paired S).getD i false) (V.getD i []))).filter fun c => !c.2.isEmpty).map fun c =>
    (c.1, dedupL c.2)

theorem tellings_paired (S : CSchema) :
    tellings S = (paired S).map fun b =>
      if b then (fun f => .comp (.comp (.prim "dedup") (.prim "concat")) f) else id := by
  simp only [tellings, paired, List.map_append, List.map_map]
  rfl

theorem paired_length (S : CSchema) (g : List String → Bool) (P Q : List Fact) :
    (newLSpec S g P Q).length = (paired S).length := by
  simp [newLSpec, paired]

/-- What is told by its members is a sequence of them. -/
theorem paired_seq (S : CSchema) (g : List String → Bool) (P Q : List Fact) :
    ∀ x ∈ (paired S).zip (newLSpec S g P Q), x.1 = true → ∀ v ∈ x.2, ∃ xs, v = .q xs := by
  have new : ∀ (b : Bool) (xs ys : List (List String × List String)),
      ∀ v ∈ newOf b (xs.map pairObj) (ys.map pairObj), ∃ zs, v = .q zs := by
    intro b xs ys v hv
    simp only [newOf] at hv
    split at hv
    · have := (List.mem_filter.mp hv).1
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp this
      exact ⟨_, rfl⟩
    · cases hv
  have part : ∀ {α : Type} (L : List α) (b : Bool) (F : α → List Obj),
      (b = true → ∀ a ∈ L, ∀ v ∈ F a, ∃ xs, v = .q xs) →
      ∀ x ∈ (L.map fun _ => b).zip (L.map F), x.1 = true → ∀ v ∈ x.2, ∃ xs, v = .q xs := by
    intro α L b F h x hx hb
    rw [List.zip_map', List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact h hb a ha
  intro x hx
  simp only [paired, newLSpec] at hx
  rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact part _ _ _ (fun _ a _ => new _ _ _) x hx
  · exact part _ _ _ (fun h => by cases h) x hx
  · exact part _ _ _ (fun h => by cases h) x hx
  · exact part _ _ _ (fun _ a _ => new _ _ _) x hx
  · exact part _ _ _ (fun h => by cases h) x hx

/-- The rows a store holds of the fact types named. -/
def table (whole : List Obj) (all : String → List (List String)) (names : List String) : Tbl :=
  names.map fun k => (k, rowsOf whole all k)

end Core.Serve

namespace Core
theorem ofType_restrict {fs : List String} (P : List Fact) {ft : String} (h : ft ∈ fs) :
    ofType (restrict fs P) ft = ofType P ft := by
  simp only [ofType, restrict, List.filter_filter]
  congr 1
  refine List.filter_congr fun f _ => ?_
  by_cases e : f.1 == ft
  · have : f.1 = ft := by simpa using e
    simp [this, h]
  · simp [e]

/-- A join reads the facts of its legs' fact types alone. -/
theorem derive_ofType {P Q : List Fact} (r : Join.JRule) (h : ∀ ft ∈ joinReads r, ofType P ft = ofType Q ft) :
    Join.derive P r = Join.derive Q r := by
  have steps : ∀ (ls : List Join.Leg) (es : List Join.Env), (∀ l ∈ ls, ofType P l.ft = ofType Q l.ft) →
      ls.foldl (Join.step P) es = ls.foldl (Join.step Q) es := by
    intro ls
    induction ls with
    | nil => exact fun _ _ => rfl
    | cons l ls ih =>
      intro es hl
      have one : Join.step P es l = Join.step Q es l := by
        simp only [Join.step, hl l List.mem_cons_self]
      rw [List.foldl_cons, List.foldl_cons, one, ih _ fun m hm => hl m (List.mem_cons_of_mem _ hm)]
  have he : Join.envsOf P r.legs = Join.envsOf Q r.legs :=
    steps _ _ fun l hl => h _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  simp only [Join.derive, he]

theorem withLits_restrict (L P : List Fact) {fs : List String} {ft : String} (h : ft ∈ fs) :
    ofType (withLits L (restrict fs P)) ft = ofType (withLits L P) ft := by
  have hr := ofType_restrict P h
  simp only [ofType, withLits, List.filter_append, List.filter_filter, List.map_append] at hr ⊢
  congr 1
  have swap : ∀ Q : List Fact, (Q.filter fun f => f.1 == ft && !L.any fun g => g.1 == f.1) =
      (Q.filter fun f => f.1 == ft).filter fun f => !L.any fun g => g.1 == ft := by
    intro Q
    rw [List.filter_filter]
    refine List.filter_congr fun f _ => ?_
    by_cases e : f.1 == ft
    · have : f.1 = ft := by simpa using e
      simp [this]
    · simp [e]
  rw [swap, swap]
  cases L.any fun g => g.1 == ft with
  | true =>
    have none_ : ∀ Q : List Fact, (Q.filter fun _ => !true) = [] := fun Q => List.filter_eq_nil_iff.mpr fun _ _ => by simp
    rw [none_, none_]
  | false => simpa using hr

/-- What each constraint finds over a population it finds over the facts of the fact types the constraints read. -/
theorem newLSpec_restrict (S : CSchema) (g : List String → Bool) (P : List Fact) {fs : List String}
    (h : ∀ ft ∈ S.readLists.flatten, ft ∈ fs) : newLSpec S g (restrict fs P) [] = newLSpec S g P [] := by
  have at_ : ∀ rs ∈ S.readLists, ∀ ft ∈ rs, ft ∈ fs := fun rs hr ft hf => h ft (List.mem_flatten.mpr ⟨rs, hr, hf⟩)
  simp only [CSchema.readLists, List.mem_append, List.mem_map] at at_
  have hu : ∀ u ∈ S.ucs, ucSpec (restrict fs P) u.1 u.2 = ucSpec P u.1 u.2 := fun u hu => by
    simp only [ucSpec, ofType_restrict P (at_ [u.1] (.inl (.inl (.inl (.inl ⟨u, hu, rfl⟩)))) u.1 (by simp))]
  have hm : ∀ m ∈ S.mcs, mcSpec (restrict fs P) m.1 m.2.1 m.2.2 = mcSpec P m.1 m.2.1 m.2.2 := fun m hm => by
    have a := at_ (mcReads m) (.inl (.inl (.inl (.inr ⟨m, hm, rfl⟩))))
    have b : (m.1.flatMap fun x => (ofType (restrict fs P) x.1).filterMap (·[x.2]?)) =
        m.1.flatMap fun x => (ofType P x.1).filterMap (·[x.2]?) := by
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      rw [ofType_restrict P (a x.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))]
    simp only [mcSpec, ofType_restrict P (a m.2.1 List.mem_cons_self)]
    rw [b]
  have ht : ∀ q ∈ S.tests, Join.derive (withLits S.lits (restrict fs P)) q = Join.derive (withLits S.lits P) q :=
    fun q hq => derive_ofType q fun ft hf => withLits_restrict _ _ (at_ _ (.inl (.inl (.inr ⟨q, hq, rfl⟩))) ft hf)
  have hx : ∀ x ∈ S.xucs, Join.derive (restrict fs P) x = Join.derive P x :=
    fun x hx => derive_ofType x fun ft hf => ofType_restrict P (at_ _ (.inl (.inr ⟨x, hx, rfl⟩)) ft hf)
  have hs : ∀ s ∈ S.subs, subViol (restrict fs P) s = subViol P s := fun s hs => by
    have a := at_ _ (.inr ⟨s, hs, rfl⟩)
    simp only [subViol, derive_ofType s.1 fun ft hf => ofType_restrict P (a ft (List.mem_append_left _ hf)),
      derive_ofType s.2 fun ft hf => ofType_restrict P (a ft (List.mem_append_right _ hf))]
  simp only [newLSpec]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact List.map_congr_left fun u h' => by rw [hu u h']
        · exact List.map_congr_left fun m h' => by rw [hm m h']
      · exact List.map_congr_left fun q h' => by rw [ht q h']
    · exact List.map_congr_left fun x h' => by rw [hx x h']
  · exact List.map_congr_left fun s h' => by rw [hs s h']

end Core

namespace Core.Serve
open Mu Algebra Publication Reach

theorem checked_restrict (S : CSchema) (ns : List String) (P : List Fact) {fs : List String}
    (h : ∀ ft ∈ S.readLists.flatten, ft ∈ fs) : checked S ns (restrict fs P) = checked S ns P := by
  simp only [checked, newLSpec_restrict S _ P h]

theorem table_restrict (whole : List Obj) (all : String → List (List String)) (names fs : List String) :
    tblFacts (table whole all (names.filter (fs.contains ·))) = restrict fs (tblFacts (table whole all names)) := by
  induction names with
  | nil => rfl
  | cons n names ih =>
    have split_ : tblFacts (table whole all (n :: names)) =
        (rowsOf whole all n).map (n, ·) ++ tblFacts (table whole all names) := by
      simp [tblFacts, table]
    have all_ : ∀ rs : List (List String), restrict fs (rs.map (n, ·)) = if fs.contains n then rs.map (n, ·) else [] := by
      intro rs
      split
      · rename_i hn
        exact List.filter_eq_self.mpr fun f hf => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
          simpa using hn
      · rename_i hn
        exact List.filter_eq_nil_iff.mpr fun f hf => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
          simpa using hn
    have both : ∀ P Q : List Fact, restrict fs (P ++ Q) = restrict fs P ++ restrict fs Q := fun _ _ => List.filter_append ..
    rw [split_, both, all_, ← ih, List.filter_cons]
    split
    · simp [tblFacts, table]
    · simp

/-- A list of violations names no constraint exactly where there is none. -/
theorem checked_nil {S : CSchema} {ns : List String} {P : List Fact}
    (all : ns.length = (newLSpec S (fun _ => true) P []).length) (full : ∀ l ∈ newLSpec S (fun _ => true) P [],
      ∀ v ∈ l, ∀ xs, v = .q xs → xs ≠ []) :
    checked S ns P = [] ↔ ∀ l ∈ newLSpec S (fun _ => true) P [], l = [] := by
  let V := newLSpec S (fun _ => true) P []
  have told : ∀ i, i < V.length → ((tellO ((paired S).getD i false) (V.getD i [])) = [] ↔ V.getD i [] = []) := by
    intro i hi
    have hp : i < (paired S).length := by rw [← paired_length S (fun _ => true) P []]; exact hi
    simp only [tellO]
    split
    · rename_i hb
      constructor
      · intro h
        cases hV : V.getD i [] with
        | nil => rfl
        | cons v l =>
          have hv : v ∈ V.getD i [] := by rw [hV]; exact List.mem_cons_self ..
          have hm : V.getD i [] ∈ V := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
          have hz : ((paired S).getD i false, V.getD i []) ∈ (paired S).zip V := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hp, Option.getD_some, Option.getD_some,
              ← List.getElem_zip (h := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hp, hi⟩)]
            exact List.getElem_mem _
          obtain ⟨xs, rfl⟩ := paired_seq S _ P [] _ hz hb v hv
          have hx := full _ hm _ hv xs rfl
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hx
          have : x ∈ dedupL ((V.getD i []).flatMap membersO) :=
            (mem_dedupL _ _).mpr (List.mem_flatMap.mpr ⟨_, hv, List.mem_cons_self ..⟩)
          rw [h] at this; cases this
      · intro h; rw [h]; rfl
    · exact Iff.rfl
  have hn : ns.length = V.length := all
  simp only [checked, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_mapIdx, Bool.not_eq_true',
    Bool.not_eq_false, List.isEmpty_iff]
  constructor
  · intro h l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have := h _ ⟨i, by omega, rfl⟩
    rw [← show V.getD i [] = V[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl]
    exact (told i hi).mp this
  · rintro h c ⟨i, hi, rfl⟩
    have hi' : i < V.length := by omega
    refine (told i hi').mpr ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact h _ (List.getElem_mem hi')

/-- What validate needs of an app, which the compile decides: a name for each constraint and no more, few enough fact
types to be numbered, and that each role a mandatory constraint reads is one its fact type has. -/
def App.checkable (A : App) : Bool :=
  let w := Reach.widths A.arity
  let fit := fun (S : CSchema) (ns : List String) =>
    ns.length == (paired S).length && S.mcPos.all fun c => (w[c.1]?).all (decide <| c.2 < ·)
  decide (A.names.length < 2 ^ 62) && fit A.S A.ns && fit A.says.D A.says.dns

/-- The answer of validate as a value. -/
def checkedO (vs : List (String × List Obj)) : List Obj := vs.map fun c => .q [.a c.1, .q c.2]

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- A list of forms, each beside a name. -/
theorem beside_run {X : Obj} {F : Nat → Form} {out : Nat → Obj} : ∀ (ns : List String) (j : Nat),
    (∀ i, i < ns.length → Ans defs reg (F (i + j)) X (out (i + j))) →
      Ans defs reg (listF (ns.mapIdx fun i n => .pair (.const (.a n)) (F (i + j)))) X
        (.q (ns.mapIdx fun i n => .q [.a n, out (i + j)]))
  | [], _, _ => .nil hd
  | n :: ns, j, h => by
    rw [List.mapIdx_cons, List.mapIdx_cons]
    refine .cons hd (.pair hd (.const hd) (h 0 (Nat.succ_pos _))) ?_
    have := beside_run ns (j + 1) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

variable (hq : DedupSpec defs reg) {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}
include hq

/-- What each constraint finds, told beside its name, those that find nothing left out. -/
theorem namedF_run {S : CSchema} {ns : List String} {V : List (List Obj)} (few : ns.length ≤ V.length)
    (seqs : ∀ x ∈ (paired S).zip V, x.1 = true → ∀ v ∈ x.2, ∃ xs, v = .q xs) (hV : V.length = (paired S).length)
    (small : ∀ l ∈ V, (l.flatMap membersO).length < 2 ^ 62) :
    Ans defs reg (namedF ns (tellings S)) (.q (V.map .q))
      (.q (((ns.mapIdx fun i n => (n, tellO ((paired S).getD i false) (V.getD i []))).filter fun c => !c.2.isEmpty).map
        fun c => .q [.a c.1, .q c.2])) := by
  let X := Obj.q (V.map .q)
  let out := fun i => tellO ((paired S).getD i false) (V.getD i [])
  have parts := beside_run (reg := reg) hd (X := X) (F := fun i => (tellings S).getD i id (.sel (i + 1)))
    (out := fun i => .q (out i)) ns 0 fun i hi => by
      simp only [Nat.add_zero]
      have hi' : i < V.length := by omega
      have hp : i < (paired S).length := by omega
      have hsel : Ans defs reg (.sel (i + 1)) X (.q (V.getD i [])) := .pure hd rfl (by
        rw [evF_sel, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi']
        rfl)
      have hm : V.getD i [] ∈ V := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
      have hz : ((paired S).getD i false, V.getD i []) ∈ (paired S).zip V := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          List.getElem?_eq_getElem hp, Option.getD_some, Option.getD_some,
          ← List.getElem_zip (h := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hp, hi'⟩)]
        exact List.getElem_mem _
      have ht : (tellings S).getD i id = if (paired S).getD i false then
          (fun f => Form.comp (.comp (.prim "dedup") (.prim "concat")) f) else id := by
        rw [tellings_paired, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hp]
        rfl
      rw [ht]
      simp only [out, tellO]
      cases hb : (paired S).getD i false with
      | false => simpa using hsel
      | true =>
        simp only [ite_true]
        have hs := seqs _ hz hb
        have joined : Ans defs reg (.prim "concat") (.q (V.getD i [])) (.q ((V.getD i []).flatMap membersO)) :=
          .pure hd rfl (by
            have : V.getD i [] = ((V.getD i []).map membersO).map .q := by
              rw [List.map_map]
              refine (List.map_id _).symm.trans (List.map_congr_left fun v hv => ?_)
              obtain ⟨xs, rfl⟩ := hs v hv
              rfl
            rw [evF_prim]
            conv => lhs; rw [this]
            rw [prim_concat, List.flatMap_def])
        have := Ans.dedup hd hq joined (small _ hm)
        exact .comp hd hsel this
  simp only [Nat.add_zero] at parts
  refine .comp hd parts (.pure hd rfl ?_)
  have hp : (ns.mapIdx fun i n => Obj.q [.a n, .q (out i)]) = (ns.mapIdx fun i n => (n, out i)).map fun c =>
      Obj.q [.a c.1, .q c.2] := by
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl
  rw [hp]
  exact filter_ev fun c _ => by
    rw [evF_comp, evF_comp, show evF (.sel 2) (Obj.q [.a c.1, .q c.2]) = some (.q c.2) from rfl, Option.bind_some,
      evF_prim, prim_null, Option.bind_some, evF_prim, prim_not]

/-- **validate answers the constraints the store violates**, each by its name with what violates it, once. -/
theorem validateIn_run (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased whole)
    {S : CSchema} {ik : String} {names ns : List String} (few : names.length < 2 ^ 62)
    (counted : ns.length ≤ (paired S).length) (placed : PosOn S.mcPos (tblFacts (table whole all names)))
    (kept : (ofType (tblFacts (table whole all names)) ik).length < 2 ^ 62)
    (small : ∀ l ∈ newLSpec S (fun _ => true) (tblFacts (table whole all names)) [],
      l.length < 2 ^ 62 ∧ (l.flatMap membersO).length < 2 ^ 62) (rest : List Obj) :
    Ans defs reg (validateIn S ik names ns) (.q (db :: rest))
      (.q ((checked S ns (tblFacts (table whole all names))).map fun c => .q [.a c.1, .q c.2])) := by
  let L := table whole all names
  let V := newLSpec S (fun _ => true) (tblFacts L) []
  have cells : Ans defs reg (cellsF names) (.q (db :: rest)) (tblObj L) :=
    .comp hd (.pure (v := .q [db, .q (names.map .a)]) hd rfl rfl) (load_run hd h fit names)
  have found : Ans defs reg (.comp (checkAllF S ik) (heldF ik)) (tblObj L) (.q (V.map .q)) :=
    .pure hd (checkAllF_noDedup S ik) (checkAllF_correct S ik (by simpa [L, table] using few) kept placed)
  have hV : V.length = (paired S).length := paired_length S _ _ _
  have named_ := namedF_run (reg := reg) hd hq (S := S) (ns := ns) (V := V) (by omega)
    (paired_seq S _ _ _) hV fun l hl => (small l hl).2
  have each_ : Ans defs reg (.alpha (.pair (.sel 1) (.comp (.prim "dedup") (.sel 2))))
      (.q (((ns.mapIdx fun i n => (n, tellO ((paired S).getD i false) (V.getD i []))).filter fun c => !c.2.isEmpty).map
        fun c => .q [.a c.1, .q c.2]))
      (.q ((checked S ns (tblFacts L)).map fun c => .q [.a c.1, .q c.2])) := by
    rw [checked, List.map_map]
    refine .each hd fun c hc => .pair hd (.pure hd rfl rfl) (.dedup hd hq (.pure hd rfl rfl) ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp (List.mem_filter.mp hc).1
    have hi' : i < V.length := by omega
    have hm : V.getD i [] ∈ V := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
    simp only [tellO]
    split
    · exact Nat.lt_of_le_of_lt (dedupL_length_le _) (small _ hm).2
    · exact (small _ hm).1
  have checks : Ans defs reg (judgedF S ik ns) (tblObj L)
      (.q ((checked S ns (tblFacts L)).map fun c => .q [.a c.1, .q c.2])) := by
    have h1 : Ans defs reg (.comp (checkAllF S ik) (heldF ik)) (tblObj L) (.q (V.map .q)) := found
    refine .comp hd (u := .q (((ns.mapIdx fun i n => (n, tellO ((paired S).getD i false) (V.getD i []))).filter fun c =>
      !c.2.isEmpty).map fun c => .q [.a c.1, .q c.2])) ?_ each_
    exact .comp hd h1 named_
  exact .comp hd cells checks

omit hd hq in
/-- A store's rows have the width of their fact type, so they have a value in each role that a constraint reads. -/
theorem placed_of (h : Answered defs reg one many whole quote db w O role all) {S : CSchema} (names : List String)
    (inside : ∀ c ∈ S.mcPos, ∀ n, w c.1 = some n → c.2 < n) : PosOn S.mcPos (tblFacts (table whole all names)) := by
  intro f hf p hp
  obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp hf
  simp only [rowsOf] at hv
  split at hv
  · exact inside _ hp _ (h.wide _ _ ((h.held _ _).mp hv))
  · cases hv

/-- **The verb validate**: the constraints the store violates, and, where the app has obligations that are not met, a
last entry, warnings, that lists those in the same way. What one sentence says of several constraints that are violated
alike is told once. -/
theorem validateVerbF_run {A : App}
    (h : Answered defs reg one many whole quote db (fun k => (Reach.widths A.arity)[k]?) O role all)
    (judged : Reach.Stands defs reg "app:judged" (judgedF A.S A.ik A.ns))
    (owing : Reach.Stands defs reg "app:owing" (judgedF A.says.D A.ik A.says.dns))
    (fit : Phrased whole) (ok : A.checkable = true)
    (kept : (ofType (tblFacts (table whole all A.names)) A.ik).length < 2 ^ 62)
    (small : ∀ S ∈ [A.S, A.says.D], ∀ l ∈ newLSpec S (fun _ => true) (tblFacts (table whole all A.names)) [],
      l.length < 2 ^ 62 ∧ (l.flatMap membersO).length < 2 ^ 62)
    (named : A.ns.length < 2 ^ 62 ∧ A.says.dns.length < 2 ^ 62) (rest : List Obj) :
    let P := tblFacts (table whole all A.names)
    let unmet := checked A.says.D A.says.dns P
    Ans defs reg (validateVerbF A) (.q (db :: rest)) (.q (dedupL (checkedO (checked A.S A.ns P)) ++
      if unmet.isEmpty then [] else [.q [.a "warnings", .q (dedupL (checkedO unmet))]])) := by
  intro P unmet
  simp only [App.checkable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨few, n1, p1⟩, n2, p2⟩ := ok
  have inside : ∀ S : CSchema, (∀ c ∈ S.mcPos, ((Reach.widths A.arity)[c.1]?).all (decide <| c.2 < ·) = true) →
      ∀ c ∈ S.mcPos, ∀ n, (Reach.widths A.arity)[c.1]? = some n → c.2 < n := by
    intro S hS c hc n hn
    have := hS c hc
    rw [hn] at this
    simpa using this
  have by_ : ∀ {k : String} {f : Form} (names : List String) {v : Obj}, primV k = .s k → Reach.Stands defs reg k f →
      Ans defs reg (.comp f (cellsF names)) (.q (db :: rest)) v →
      Ans defs reg (.comp (.prim k) (cellsF names)) (.q (db :: rest)) v := by
    intro k f names v hk hs hv
    have same : Parts.Same defs reg (.prim k) f := by rw [Parts.Same, Form.toV, hk]; exact hs
    unfold Ans at hv ⊢
    rw [show Den defs reg _ = Den defs reg _ from Parts.same_comp hd.base same (g := cellsF names) rfl]
    exact hv
  have short : ∀ (S : CSchema) {ns : List String}, ns.length < 2 ^ 62 → (checkedO (checked S ns P)).length < 2 ^ 62 := by
    intro S ns hs
    refine Nat.lt_of_le_of_lt ?_ hs
    rw [checkedO, List.length_map, checked, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_mapIdx ..))
  have first := Ans.dedup hd hq (by_ A.names rfl judged (validateIn_run (rest := rest) hd hq h fit few (Nat.le_of_eq n1)
    (placed_of h A.names (inside _ p1)) kept (small _ (List.mem_cons_self ..)))) (short A.S named.1)
  have reads : A.owedReads = A.names.filter ((A.ik :: A.says.D.readLists.flatten).contains ·) := by
    unfold App.owedReads
    exact List.filter_congr fun _ _ => Std.HashSet.contains_ofList
  have own := table_restrict whole all A.names (A.ik :: A.says.D.readLists.flatten)
  have among : ∀ ft ∈ A.says.D.readLists.flatten, ft ∈ A.ik :: A.says.D.readLists.flatten :=
    fun _ => List.mem_cons_of_mem _
  have second : Ans defs reg (.comp (.prim "dedup") (.comp (.prim "app:owing") (cellsF A.owedReads))) (.q (db :: rest))
      (.q (dedupL (checkedO unmet))) := by
    refine Ans.dedup hd hq (by_ A.owedReads rfl owing ?_) (short A.says.D named.2)
    have run := validateIn_run (rest := rest) hd hq h fit (names := A.owedReads) (S := A.says.D) (ik := A.ik)
      (by rw [reads]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) few) (Nat.le_of_eq n2)
      (placed_of h A.owedReads (inside _ p2))
      (by rw [reads, own, ofType_restrict _ List.mem_cons_self]; exact kept)
      (by rw [reads, own, newLSpec_restrict _ _ _ among]
          exact small _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [reads, own, checked_restrict _ _ _ among] at run
    rw [reads]
    exact run
  have none_ : A.says.dns.isEmpty = true → unmet = [] := by
    intro he
    simp only [unmet, checked, List.isEmpty_iff.mp he]
    rfl
  rw [validateVerbF]
  cases he : A.says.dns.isEmpty with
  | true =>
    simp only [↓reduceIte, none_ he, List.isEmpty_nil, List.append_nil]
    exact first
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have two : Ans defs reg (.pair (validateF A) (unmetF A)) (.q (db :: rest))
        (.q [.q (dedupL (checkedO (checked A.S A.ns P))), .q (dedupL (checkedO unmet))]) := by
      refine .pair hd first ?_
      rw [unmetF, he]
      exact second
    refine .comp hd two ?_
    have hn : unmet.isEmpty = (dedupL (checkedO unmet)).isEmpty := by
      have once : ∀ l : List Obj, (dedupL l).isEmpty = l.isEmpty := fun l => by
        rw [Bool.eq_iff_iff]
        simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_dedupL]
      rw [once]
      cases unmet <;> rfl
    refine .pure hd rfl ?_
    have test : evF (.comp (.prim "null") (.sel 2)) (.q [.q (dedupL (checkedO (checked A.S A.ns P))),
        .q (dedupL (checkedO unmet))]) = some (tv (dedupL (checkedO unmet)).isEmpty) := by
      rw [evF_comp, show evF (.sel 2) _ = some (.q (dedupL (checkedO unmet))) from rfl, Option.bind_some, evF_prim, prim_null]
    rw [hn]
    cases hb : (dedupL (checkedO unmet)).isEmpty with
    | true =>
      rw [evF_cond_T _ _ _ _ (by rw [test, hb]; rfl)]
      simp only [↓reduceIte, List.append_nil]
      rfl
    | false =>
      rw [evF_cond_F _ _ _ _ (by rw [test, hb]; rfl)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evF_comp, evF_listF]
      show prim "concat" (.q ([_, _].map .q)) = _
      rw [prim_concat]
      simp

end
end Core.Serve
