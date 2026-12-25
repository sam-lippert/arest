import LambdaHost.Core.Observe
import LambdaHost.Core.DefaultForms

/-! # The constraints a change wakes

A write is judged by the constraints that read a fact type it changes. The changed facts' types find those
constraints by key (numbersF), and each is found by its number, by halving the list of all constraints (pickF), so of
n constraints a write that wakes w of them decides w, each found in as many tests as n has binary digits, and the
others are not asked: wokenF_correct says what the woken ones answer and asks nothing of the rest. What is left out is
nothing: over a closed delta, outside which the two populations agree, a constraint that reads no changed fact type
adds no violation (quiet). -/
namespace Core.Woken
open Join

/-- A check of a change: the name it is refused under, the fact types it reads, and the form of its new violations. -/
structure Check where
  name : String
  reads : List String
  form : Form

/-- A change wakes a check that reads the fact type of one of its facts. -/
def Check.Woken (c : Check) (I : List Fact) : Prop := ∃ f ∈ I, f.1 ∈ c.reads

/-! ### A form found by its number -/

/-- Over ⟨number, x⟩: what the form of that number, counted from o, answers of x, found by halving the list. -/
def pickF : List Form → Nat → Form
  | [], _ => .const (.q [])
  | [f], _ => .comp f (.sel 2)
  | f :: g :: fs, o =>
    .cond (.comp (.prim "gt") (.pair (.const (.n (o + (fs.length + 2) / 2))) (.sel 1)))
      (pickF ((f :: g :: fs).take ((fs.length + 2) / 2)) o)
      (pickF ((f :: g :: fs).drop ((fs.length + 2) / 2)) (o + (fs.length + 2) / 2))
termination_by fs => fs.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

theorem pickF_correct (x : Obj) (fs : List Form) (o i : Nat) (f : Form) (h : fs[i]? = some f) :
    evF (pickF fs o) (.q [.n (o + i), x]) = evF f x := by
  induction fs, o using pickF.induct generalizing i with
  | case1 o => simp at h
  | case2 g o =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [pickF, evF_comp, evF_sel]
    | succ i => simp at h
  | case3 a b fs o ihl ihr =>
    rw [pickF, Compare.evF_cond_tv (b := decide (o + i < o + (fs.length + 2) / 2))]
    · by_cases hi : i < (fs.length + 2) / 2
      · simp only [Nat.add_lt_add_iff_left, hi, decide_true, ite_true]
        exact ihl i (by rw [List.getElem?_take_of_lt hi]; exact h)
      · simp only [Nat.add_lt_add_iff_left, hi, decide_false, Bool.false_eq_true, ite_false]
        have e : o + i = o + (fs.length + 2) / 2 + (i - (fs.length + 2) / 2) := by omega
        rw [e]
        exact ihr _ (by rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]; exact h)
    · simp [evF_comp, evF_pair, evF_sel, evF_const, evF_prim, prim_gt_n]

/-! ### The numbers a change's fact types wake -/

theorem dedup_map {α : Type} (g : α → Obj) : ∀ xs : List α,
    ∃ ys : List α, dedupL (xs.map g) = ys.map g ∧ ∀ y ∈ ys, y ∈ xs
  | [] => ⟨[], rfl, by simp⟩
  | x :: xs => by
    obtain ⟨ys, he, hm⟩ := dedup_map g xs
    simp only [List.map_cons, dedupL]
    split
    · exact ⟨ys, he, fun y hy => List.mem_cons_of_mem _ (hm y hy)⟩
    · refine ⟨x :: ys, by rw [he]; rfl, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm y hy)

/-- The members of a list without its repeats are the list's, under a function that tells them apart. -/
theorem dedup_mem {α : Type} (g : α → Obj) (hg : ∀ a b, g a = g b → a = b) (xs : List α) :
    ∃ ys : List α, dedupL (xs.map g) = ys.map g ∧ ∀ y, y ∈ ys ↔ y ∈ xs := by
  obtain ⟨ys, he, hm⟩ := dedup_map g xs
  refine ⟨ys, he, fun y => ⟨hm y, fun hy => ?_⟩⟩
  have h := (mem_dedupL (g y) (xs.map g)).mpr (List.mem_map_of_mem hy)
  rw [he] at h
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  exact hg _ _ e ▸ hz

/-- Each fact type some check reads with the numbers of the checks that read it. -/
def wakes (cs : List Check) : List (String × Array Nat) := (posIndex Check.reads cs).toList

theorem mem_wakes (cs : List Check) (k : String) (n : Nat) :
    (∃ p ∈ wakes cs, p.1 = k ∧ n ∈ p.2.toList) ↔ ∃ c, cs[n]? = some c ∧ k ∈ c.reads := by
  rw [← mem_posIndex Check.reads cs k n]
  simp only [wakes, Prod.exists, Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getD_eq_getD_getElem?]
  constructor
  · rintro ⟨a, b, h, rfl, hn⟩
    simpa [h] using hn
  · intro hn
    cases h : (posIndex Check.reads cs)[k]? with
    | none => simp [h] at hn
    | some b => exact ⟨k, b, h, rfl, by simpa [h] using hn⟩

/-- The numbers by fact type, as an index. -/
def wakeIx (cs : List Check) : Obj := keyedIx ((wakes cs).map fun p => .q (.a p.1 :: p.2.toList.map .n))

/-- Over ⟨closure, loaded slice, closed delta, …⟩: the numbers of the checks its delta wakes, each once. -/
def numbersF (cs : List Check) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.comp (.prim "concat") (.comp (.alpha (.prim "tl"))
    (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const (wakeIx cs)))))))
      (.comp (.prim "dedup") (.comp (.alpha (.sel 1)) (.sel 3)))))

theorem numbersF_correct {cs : List Check} (hn : (wakes cs).length < 2 ^ 62) {x : Obj} {I : List Fact}
    (hI : evF (.sel 3) x = some (popObj I)) :
    ∃ ns : List Nat, evF (numbersF cs) x = some (.q (ns.map .n)) ∧
      ∀ n, n ∈ ns ↔ ∃ c, cs[n]? = some c ∧ c.Woken I := by
  obtain ⟨ks, hk, hkm⟩ := dedup_mem Obj.a (fun a b h => by injection h) (I.map (·.1))
  let g : String → List Nat := fun k => ((wakes cs).filter fun p => p.1 == k).flatMap fun p => p.2.toList
  have hat : ∀ k ∈ ks, evF (.comp (.prim "concat") (.comp (.alpha (.prim "tl"))
      (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const (wakeIx cs)))))) (Obj.a k) =
      some (.q ((g k).map .n)) := by
    intro k _
    have h := (keyedIx_find (wakes cs) (·.1) (fun p => p.2.toList.map .n) hn k).1
    rw [evF_comp, evF_comp, evF_comp, evF_pair]
    simp only [evF_prim, evF_const, wakeIx, show prim "id" (Obj.a k) = some (.a k) by simp [prim], Option.bind_some]
    rw [h, Option.bind_some, evF_alpha, mapM_map_some _ _ (fun p => .q (p.2.toList.map .n)) _
      (fun p _ => by rw [evF_prim, prim_tl]), Option.map_some, Option.bind_some, evF_prim, prim_concat_map]
    simp only [g, List.map_flatMap]
  obtain ⟨ns, he, hm⟩ := dedup_mem Obj.n (fun a b h => by injection h) (ks.flatMap g)
  refine ⟨ns, ?_, fun n => ?_⟩
  · have h1 : evF (.alpha (.sel 1)) (popObj I) = some (.q ((I.map (·.1)).map .a)) := by
      rw [popObj, evF_alpha, mapM_map_some _ _ (fun f : Fact => Obj.a f.1) _
        (fun f _ => by simp [Fact.obj, evF_sel]), Option.map_some, List.map_map]
      rfl
    rw [numbersF, evF_comp, evF_comp, evF_comp, evF_comp, evF_comp, hI, Option.bind_some, h1, Option.bind_some,
      evF_prim, prim_dedup, hk, Option.bind_some, evF_alpha, mapM_map_some _ _ (fun k => .q ((g k).map .n)) _ hat,
      Option.map_some, Option.bind_some, evF_prim, prim_concat_map, Option.bind_some, evF_prim, prim_dedup]
    rw [show (ks.flatMap fun a => (g a).map Obj.n) = (ks.flatMap g).map Obj.n by rw [List.map_flatMap], he]
  · rw [hm, List.mem_flatMap]
    have hg : ∀ k, n ∈ g k ↔ ∃ c, cs[n]? = some c ∧ k ∈ c.reads := by
      intro k
      rw [← mem_wakes]
      simp only [g, List.mem_flatMap, List.mem_filter, beq_iff_eq]
      exact ⟨fun ⟨p, ⟨hp, e⟩, h⟩ => ⟨p, hp, e, h⟩, fun ⟨p, hp, e, h⟩ => ⟨p, ⟨hp, e⟩, h⟩⟩
    simp only [hg, hkm, List.mem_map, Check.Woken]
    constructor
    · rintro ⟨k, ⟨f, hf, rfl⟩, c, hc, hr⟩
      exact ⟨c, hc, f, hf, hr⟩
    · rintro ⟨c, hc, f, hf, hr⟩
      exact ⟨f.1, ⟨f, hf, rfl⟩, c, hc, hr⟩

/-! ### What the woken checks answer -/

/-- Over ⟨closure, loaded slice, closed delta, …⟩: each check the delta wakes that finds a new violation, as its name
and what it finds. -/
def wokenF (cs : List Check) : Form :=
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha (pickF (cs.map fun c => .pair (.const (.a c.name)) c.form) 0))
      (.comp (.prim "distr") (.pair (numbersF cs) (.prim "id"))))

/-- The woken checks with a new violation are answered, each with its name and all it finds, and no other is asked:
the statement wants an answer of the woken ones alone. -/
theorem wokenF_correct {cs : List Check} (hn : (wakes cs).length < 2 ^ 62) {x : Obj} {I : List Fact}
    (hI : evF (.sel 3) x = some (popObj I)) (v : Check → List Obj)
    (hv : ∀ c ∈ cs, c.Woken I → evF c.form x = some (.q (v c))) :
    ∃ L : List Check, evF (wokenF cs) x = some (.q (L.map fun c => .q [.a c.name, .q (v c)])) ∧
      ∀ c, c ∈ L ↔ c ∈ cs ∧ c.Woken I ∧ v c ≠ [] := by
  obtain ⟨ns, hns, hm⟩ := numbersF_correct hn hI
  let L0 : List Check := ns.filterMap (cs[·]?)
  let ans : Check → Obj := fun c => .q [.a c.name, .q (v c)]
  have h0 : ∀ c, c ∈ L0 ↔ c ∈ cs ∧ c.Woken I := by
    intro c
    simp only [L0, List.mem_filterMap, hm]
    constructor
    · rintro ⟨n, ⟨d, hd, hw⟩, hc⟩
      rw [hd] at hc
      injection hc with hc
      subst hc
      exact ⟨List.mem_of_getElem? hd, hw⟩
    · rintro ⟨hc, hw⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hc
      exact ⟨n, ⟨c, hn, hw⟩, hn⟩
  have hp : ∀ ms : List Nat, (∀ n ∈ ms, ∃ c, cs[n]? = some c ∧ c.Woken I) →
      (ms.map fun n => Obj.q [.n n, x]).mapM (evF (pickF (cs.map fun c => .pair (.const (.a c.name)) c.form) 0)) =
        some ((ms.filterMap (cs[·]?)).map ans) := by
    intro ms
    induction ms with
    | nil => intro _; rfl
    | cons n ms ih =>
      intro h
      obtain ⟨c, hc, hw⟩ := h n List.mem_cons_self
      have e : evF (pickF (cs.map fun c => .pair (.const (.a c.name)) c.form) 0) (.q [.n n, x]) = some (ans c) := by
        have h := pickF_correct x (cs.map fun c => .pair (.const (.a c.name)) c.form) 0 n
          (.pair (.const (.a c.name)) c.form) (by rw [List.getElem?_map, hc]; rfl)
        rw [Nat.zero_add] at h
        rw [h, evF_pair, evF_const, hv c (List.mem_of_getElem? hc) hw]
        rfl
      rw [List.map_cons, List.mapM_cons, e, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
      simp [hc]
  refine ⟨L0.filter fun c => !(v c).isEmpty, ?_, fun c => ?_⟩
  · have hid : evF (.prim "id") x = some x := by simp [evF_prim, prim]
    rw [wokenF, evF_comp, evF_comp, evF_comp, evF_pair, hns, hid]
    simp only [Option.bind_some]
    rw [evF_prim, prim_distr, Option.bind_some, evF_alpha, List.map_map]
    rw [show ((fun y => Obj.q [y, x]) ∘ Obj.n) = fun n => Obj.q [.n n, x] from rfl, hp ns fun n h => (hm n).mp h,
      Option.map_some, Option.bind_some]
    have ht : ∀ c, evF (.comp (.prim "not") (.comp (.prim "null") (.sel 2))) (ans c) = some (tv !(v c).isEmpty) := by
      intro c
      simp [ans, evF_comp, evF_sel, evF_prim, prim_null, prim_not]
    rw [evF_filter _ _ (by intro y hy; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy; rw [ht]; rfl), List.filter_map]
    congr 3
    exact List.filter_congr fun c _ => by simp only [Function.comp_apply, ht, holds_tv]
  · rw [List.mem_filter, h0]
    simp [and_assoc]

/-! ### A schema's checks -/

/-- What a form finds over ⟨closure, loaded slice⟩, over those two and more. -/
def overF (w : Form) : Form := .comp w (.pair (.sel 1) (.sel 2))

/-- Each constraint's check without its name, in the order the schema lists the constraints: the fact types it reads
and the form of the violations a change adds. A mandatory or a test can instead have a check of its own. A test is
decided where one of its legs observes a changed fact. -/
def checksOf (S : CSchema) (mandatory : (List (String × Nat) × String × Nat) → Option Form)
    (test : JRule → Option Form) : List (List String × Form) :=
  (S.ucs.map fun u => ([u.1], overF (newViolVF (ucVF u.1 u.2) (ucViolF u.1 u.2)))) ++
    (S.mcs.map fun m => (mcReads m, (mandatory m).getD (overF (newViolF (compileMC m.1 m.2.1 m.2.2))))) ++
      (S.tests.map fun q => (joinReads q,
        (test q).getD (Observe.observedAddF q (newViolF (overLits S q (JoinForm.compileJR q)))))) ++
        (S.xucs.map fun x => (joinReads x, overF (newViolVF (xucVF x) (xucViolF x)))) ++
          S.subs.map fun s => (subReads s, overF (newViolF (subViolF s)))

/-- The schema's checks under the names of its constraints, given in the same order. -/
def checks (ns : List String) (cs : List (List String × Form)) : List Check :=
  cs.mapIdx fun i c => ⟨ns.getD i "", c.1, c.2⟩

/-- What a change adds to a constraint's violations: those over the closure that the loaded slice does not have. -/
def added (S : CSchema) (C P : List Fact) : List (List String × List Obj) :=
  (S.ucs.map fun u => ([u.1], except ((ucSpec C u.1 u.2).map pairObj) ((ucSpec P u.1 u.2).map pairObj))) ++
    (S.mcs.map fun m => (mcReads m, except ((mcSpec C m.1 m.2.1 m.2.2).map .a) ((mcSpec P m.1 m.2.1 m.2.2).map .a))) ++
      (S.tests.map fun q => (joinReads q, except ((Join.derive (withLits S.lits C) q).map Fact.obj)
        ((Join.derive (withLits S.lits P) q).map Fact.obj))) ++
        (S.xucs.map fun x => (joinReads x, except ((ucSpec (Join.derive C x) x.head (xucKs x)).map pairObj)
          ((ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj))) ++
          S.subs.map fun s => (subReads s, except ((subViol C s).map Fact.obj) ((subViol P s).map Fact.obj))

theorem except_sub {α : Type} {g : α → Obj} {xs ys : List α} (h : ∀ a ∈ xs, a ∈ ys) :
    except (xs.map g) (ys.map g) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro o ho
  obtain ⟨hx, hy⟩ := mem_except.mp ho
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact hy (List.mem_map_of_mem (h a ha))

theorem ucSpec_sub {A B : List Fact} {ft : String} (ks : List Nat) (h : ∀ x, (ft, x) ∈ A ↔ (ft, x) ∈ B) :
    ∀ p ∈ ucSpec A ft ks, p ∈ ucSpec B ft ks := by
  rintro ⟨x, y⟩ hp
  rw [mem_ucSpec, mem_ofType, mem_ofType] at hp ⊢
  rwa [← h x, ← h y]

/-- A constraint that reads no changed fact type adds no violation. -/
theorem quiet (S : CSchema) {C P I : List Fact} (outside : ∀ f, f ∉ I → (f ∈ C ↔ f ∈ P)) :
    ∀ c ∈ added S C P, (∀ f ∈ I, f.1 ∉ c.1) → c.2 = [] := by
  have same : ∀ fs : List String, (∀ f ∈ I, f.1 ∉ fs) → SameOn fs C P := fun fs h ft hft v =>
    outside (ft, v) fun hf => h _ hf hft
  have dsub : ∀ {A B : List Fact} (q : JRule), SameOn (joinReads q) A B →
      ∀ f ∈ Join.derive A q, f ∈ Join.derive B q := fun q h f hf => (derive_sameOn q h f).mp hf
  intro c hc hq
  simp only [added, List.mem_append, List.mem_map] at hc
  rcases hc with ((((⟨u, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨s, _, rfl⟩)
  · exact except_sub (ucSpec_sub _ fun x => same _ hq u.1 (by simp) x)
  · have h := same _ hq
    refine except_sub fun a ha => ?_
    have col : ∀ (f : String), f ∈ mcReads m → ∀ p : Nat,
        a ∈ (ofType C f).filterMap (·[p]?) ↔ a ∈ (ofType P f).filterMap (·[p]?) := by
      intro f hf p
      simp only [List.mem_filterMap, mem_ofType]
      exact ⟨fun ⟨r, hr, e⟩ => ⟨r, (h f hf r).mp hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, (h f hf r).mpr hr, e⟩⟩
    have hw : ((ofType C m.2.1).filterMap (·[m.2.2]?)).contains a =
        ((ofType P m.2.1).filterMap (·[m.2.2]?)).contains a := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      exact col _ (by simp [mcReads]) _
    simp only [mcSpec, List.mem_filter, List.mem_flatMap, hw] at ha ⊢
    obtain ⟨⟨fp, hfp, hx⟩, hn⟩ := ha
    exact ⟨⟨fp, hfp, (col fp.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hfp)) fp.2).mp hx⟩, hn⟩
  · refine except_sub (dsub q fun ft hft v => ?_)
    simp only [mem_withLits, same _ hq ft hft v]
  · refine except_sub (ucSpec_sub _ fun v => ?_)
    exact derive_sameOn x (same _ hq) (x.head, v)
  · refine except_sub fun f hf => ?_
    have h := same _ hq
    rw [mem_subViol] at hf ⊢
    rwa [← derive_sameOn s.1 (fun ft hft => h ft (List.mem_append_left _ hft)) f,
      ← derive_sameOn s.2 (fun ft hft => h ft (List.mem_append_right _ hft)) f]

theorem overF_correct {w : Form} {C P : List Fact} {rest : List Obj} {zs : List Obj}
    (hw : evF w (.q [popObj C, popObj P]) = some (.q zs)) :
    evF (overF w) (.q (popObj C :: popObj P :: rest)) = some (.q zs) := by
  simp [overF, evF_comp, evF_pair, evF_sel, hw]

/-- Each constraint's form answers what the change adds to its violations, over a closed delta. -/
theorem checksOf_correct (S : CSchema) {C P I : List Fact} (hC : PosOn S.mcPos C) (hP : PosOn S.mcPos P)
    (outside : ∀ f, f ∉ I → (f ∈ C ↔ f ∈ P)) :
    (checksOf S (fun _ => none) fun _ => none).map (fun c => (c.1, evF c.2 (.q [popObj C, popObj P, popObj I]))) =
      (added S C P).map fun c => (c.1, some (.q c.2)) := by
  have hmc : ∀ (Q : List Fact), PosOn S.mcPos Q → ∀ m ∈ S.mcs,
      evF (compileMC m.1 m.2.1 m.2.2) (popObj Q) = some (.q ((mcSpec Q m.1 m.2.1 m.2.2).map .a)) := fun Q hQ m hm =>
    compileMC_correct Q m.1 m.2.1 m.2.2 (fun fp hfp => posOn_arity hQ (mc_role_pos hm hfp)) (posOn_arity hQ (mc_pos hm))
  have htest : ∀ (Q : List Fact) (q : JRule), evF (overLits S q (JoinForm.compileJR q)) (popObj Q) =
      some (.q ((Join.derive (withLits S.lits Q) q).map Fact.obj)) := by
    intro Q q
    rw [overLits_correct, JoinForm.compileJR_correct (withLits (litsFor S q) Q) q, derive_litsFor]
  simp only [checksOf, added, List.map_append, List.map_map, Option.getD_none]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · refine List.map_congr_left fun u _ => ?_
          simp only [Function.comp_apply]
          rw [overF_correct (newViolVF_correct _ _ _ _ _ _ (by rw [ucVF_correct, List.isEmpty_map])
            (ucViolF_correct C u.1 u.2) (ucViolF_correct P u.1 u.2))]
        · refine List.map_congr_left fun m hm => ?_
          simp only [Function.comp_apply]
          rw [overF_correct (newViolF_correct _ _ _ _ _ (hmc C hC m hm) (hmc P hP m hm))]
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply]
        rw [Observe.observedAddF_exact S.lits q _ C P I outside (newViolF_correct _ _ _ _ _ (htest C q) (htest P q))]
    · refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      rw [overF_correct (newViolVF_correct _ _ _ _ _ _ (by rw [xucVF_correct, List.isEmpty_map])
        (xucViolF_correct C x) (xucViolF_correct P x))]
  · refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    rw [overF_correct (newViolF_correct _ _ _ _ _ (subViolF_correct C s) (subViolF_correct P s))]

structure Correct : Prop where
  pick : ∀ x fs o i (f : Form), fs[i]? = some f → evF (pickF fs o) (.q [.n (o + i), x]) = evF f x
  woken : ∀ (cs : List Check), (wakes cs).length < 2 ^ 62 → ∀ (x : Obj) (I : List Fact),
    evF (.sel 3) x = some (popObj I) → ∀ v : Check → List Obj,
      (∀ c ∈ cs, c.Woken I → evF c.form x = some (.q (v c))) →
        ∃ L : List Check, evF (wokenF cs) x = some (.q (L.map fun c => .q [.a c.name, .q (v c)])) ∧
          ∀ c, c ∈ L ↔ c ∈ cs ∧ c.Woken I ∧ v c ≠ []
  exact : ∀ (S : CSchema) (C P I : List Fact), PosOn S.mcPos C → PosOn S.mcPos P →
    (∀ f, f ∉ I → (f ∈ C ↔ f ∈ P)) →
      (checksOf S (fun _ => none) fun _ => none).map (fun c => (c.1, evF c.2 (.q [popObj C, popObj P, popObj I]))) =
        (added S C P).map fun c => (c.1, some (.q c.2))
  quiet : ∀ (S : CSchema) (C P I : List Fact), (∀ f, f ∉ I → (f ∈ C ↔ f ∈ P)) →
    ∀ c ∈ added S C P, (∀ f ∈ I, f.1 ∉ c.1) → c.2 = []

theorem correct : Correct where
  pick := pickF_correct
  woken := fun _ hn _ _ hI v hv => wokenF_correct hn hI v hv
  exact := fun S _ _ _ hC hP outside => checksOf_correct S hC hP outside
  quiet := fun S _ _ _ outside => quiet S outside

end Core.Woken
