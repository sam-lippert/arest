import LambdaHost.Core.Delta
/-
A write judged from what it adds is judged exactly where nothing it adds can falsify what the closing derived. A served
store is kept as the model of its entered facts, and a write's facts are closed over it by the strata of the schema's
levels, its aggregates among them (rulesA, closeStrataT). The closing only adds facts, while the model is not monotone:
a rule's denied leg stops a derivation once a fact of its fact type holds, and an aggregate's answer changes with the
facts it reads. Two checks over what the closing adds find each such case: the facts of the table a rule stops deriving
once a denied leg reads a fact the write adds (killsSpec, each rule with that leg said and reading only what the write
adds that the table lacks), and the facts the write adds that the table lacks of a fact type an aggregate reads
(newOfSpec). Where both are empty, no fact the write adds stops a derivation the table holds (noKill_of_kills) and
every aggregate reads what it read (noAggChange_of_new). The checks and the judged write run as one form under the mu
(judgeTV, placedJV). What they decide of a store, whose fact types may have defaults, is write_exact (DefaultWrite),
and DeltaExact states it for app_from_facts (DefaultExact).
-/
namespace Core
open Finiteness Mu Algebra

/-- No fact Q holds that L lacks kills a fact of L: where such a fact matches a rule's denied leg under an assignment
whose said legs L holds and that passes the rule's comparisons, L lacks the rule's consequent under it. -/
def NoKill (ps : List (List Join.JRule × List Agg.ARule)) (L Q : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ r ∈ p.1, ∀ l ∈ r.legs, l.neg = true → Join.Safe { r with legs := saidOf r } → ∀ σ : Nat → String,
    (l.ft, l.args.map (Join.ev σ)) ∈ Q → (l.ft, l.args.map (Join.ev σ)) ∉ L →
    (∀ l' ∈ r.legs, l'.neg = false → (l'.ft, l'.args.map (Join.ev σ)) ∈ L) →
    (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) →
    (r.head, r.out.map (Join.ev σ)) ∉ L

/-- Of each fact type an aggregate reads, Q holds no fact L lacks. -/
def NoAggChange (ps : List (List Join.JRule × List Agg.ARule)) (L Q : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ a ∈ p.2, ∀ l ∈ a.jr.legs, ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ L

/-- Two assignments that agree on the variables of arguments give them the same values. -/
theorem map_ev_eq {σ τ : Nat → String} : ∀ {as : List Join.Arg}, (∀ i ∈ Join.vars as, τ i = σ i) →
    as.map (Join.ev τ) = as.map (Join.ev σ)
  | [], _ => rfl
  | .var i :: as, h => by
    have hi : τ i = σ i := h i (by simp [Join.vars])
    have hr := map_ev_eq (as := as) fun j hj => h j (by simp only [Join.vars, List.filterMap_cons] at hj ⊢; simp [hj])
    simp only [List.map_cons, Join.ev, hi, hr]
  | .val c :: as, h => by
    have hr := map_ev_eq (as := as) fun j hj => h j (by simpa [Join.vars] using hj)
    simp only [List.map_cons, Join.ev, hr]

/-- A count answers the number of a group's values, whatever their order. -/
theorem evF_countF (xs : List Obj) : evF Agg.countF (.q xs) = prim "ntoa" (.n xs.length) := by
  rw [Agg.countF, evF_comp, evF_prim, prim_length, Option.bind_some, evF_prim]

/-- A count reads only which rows its join derives: over two populations its join derives the same facts over, it
derives the same facts. -/
theorem count_same {a : Agg.ARule} (hc : a.op = .count) {P Q : List Fact}
    (h : Same (Join.derive P a.jr) (Join.derive Q a.jr)) : Same (a.derive P) (a.derive Q) := by
  have hrows : (a.rows P).Perm (a.rows Q) := by
    refine (List.perm_ext_iff_of_nodup (nodup_ddS _) (nodup_ddS _)).mpr fun x => ?_
    simp only [mem_ddS, List.mem_map]
    exact ⟨fun ⟨f, hf, he⟩ => ⟨f, (h f).mp hf, he⟩, fun ⟨f, hf, he⟩ => ⟨f, (h f).mpr hf, he⟩⟩
  have hkeys : ∀ k, k ∈ a.keys P ↔ k ∈ a.keys Q := fun k => by
    simp only [Agg.ARule.keys, mem_ddS, List.mem_map]
    exact ⟨fun ⟨r, hr, he⟩ => ⟨r, hrows.mem_iff.mp hr, he⟩, fun ⟨r, hr, he⟩ => ⟨r, hrows.mem_iff.mpr hr, he⟩⟩
  have hfact : ∀ k, a.fact? P k = a.fact? Q k := fun k => by
    have hl : (a.vals P k).length = (a.vals Q k).length := ((hrows.filter _).filterMap _).length_eq
    simp only [Agg.ARule.fact?, Agg.ARule.fold, hc, Agg.AggOp.fold, evF_countF, List.length_map, hl]
  intro f
  simp only [Agg.ARule.derive, List.mem_filterMap]
  exact ⟨fun ⟨k, hk, hf⟩ => ⟨k, (hkeys k).mp hk, (hfact k) ▸ hf⟩,
    fun ⟨k, hk, hf⟩ => ⟨k, (hkeys k).mpr hk, (hfact k).symm ▸ hf⟩⟩

/-- A rule with its denied leg l said, before its said legs: what it derives from facts of l's fact type are the facts
such a fact stops the rule deriving. -/
def killR (r : Join.JRule) (l : Join.Leg) : Join.JRule := { r with legs := { l with neg := false } :: saidOf r }

/-- Each rule of the strata Rs with each of its denied legs. -/
def killPairs (Rs : List (List Join.JRule)) : List (Join.JRule × Join.Leg) :=
  Rs.flatMap fun Rk => Rk.flatMap fun r => (negLegs r).map (r, ·)

/-- What the rule r derives, its denied leg l said and reading the facts of A that B lacks and its said legs reading B
and A, of the facts B holds. -/
def killRSpec (B A : List Fact) (r : Join.JRule) (l : Join.Leg) : List Fact :=
  (Join.deriveFrom (B ++ A) (A.filter fun f => !decide (f ∈ B)) (killR r l)).filter fun f => decide (f ∈ B)

/-- The facts of B that the facts A adds can stop a rule deriving: for each rule of the strata Rs and each of its denied
legs, what the rule derives where that leg reads the facts of A that B lacks and its said legs read B and A, of the
facts B holds. -/
def killsSpec (Rs : List (List Join.JRule)) (B A : List Fact) : List Fact :=
  (killPairs Rs).flatMap fun p => killRSpec B A p.1 p.2

/-- The fact types the schema's aggregates read. -/
def aggReads (S : CSchema) : List String := S.aggs.flatMap fun a => a.jr.legs.map (·.ft)

/-- The facts of A that B lacks, of the fact types fts. -/
def newOfSpec (fts : List String) (B A : List Fact) : List Fact :=
  fts.flatMap fun t => (ofType (A.filter fun f => !decide (f ∈ B)) t).map (t, ·)

theorem mem_newOfSpec {fts : List String} {B A : List Fact} {f : Fact} :
    f ∈ newOfSpec fts B A ↔ f.1 ∈ fts ∧ f ∈ A ∧ f ∉ B := by
  constructor
  · intro h
    obtain ⟨t, ht, hf⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
    have h2 := List.mem_filter.mp (mem_ofType.mp hv)
    exact ⟨ht, h2.1, by simpa using h2.2⟩
  · rintro ⟨ht, hA, hB⟩
    exact List.mem_flatMap.mpr ⟨f.1, ht, List.mem_map.mpr ⟨f.2,
      mem_ofType.mpr (List.mem_filter.mpr ⟨hA, by simpa using hB⟩), rfl⟩⟩

theorem safe_killR {r : Join.JRule} (l : Join.Leg) (hs : Join.Safe { r with legs := saidOf r }) :
    Join.Safe { killR r l with legs := { l with neg := false } :: saidOf r } :=
  ⟨fun i hi => by obtain ⟨l', hl', hil⟩ := hs.1 i hi; exact ⟨l', List.mem_cons_of_mem _ hl', hil⟩,
    fun c hc i hi => by obtain ⟨l', hl', hil⟩ := hs.2 c hc i hi; exact ⟨l', List.mem_cons_of_mem _ hl', hil⟩⟩

/-- Where no rule of the strata, a denied leg of it reading what A adds that B lacks, derives a fact B holds: of what a
population holding no more than B and A holds, no fact L, the facts of B, lacks kills a fact of L. -/
theorem noKill_of_kills {ps : List (List Join.JRule × List Agg.ARule)} {B A L Q : List Fact}
    (hk : killsSpec (ps.map Prod.fst) B A = []) (hL : Same L B) (hQ : Sub Q (B ++ A)) : NoKill ps L Q := by
  intro p hp r hr l hl hn hs σ hyQ hyL hsaid hcmp hhead
  have hlB : (l.ft, l.args.map (Join.ev σ)) ∉ B := fun h => hyL ((hL _).mpr h)
  have hyD : (l.ft, l.args.map (Join.ev σ)) ∈ A.filter fun f => !decide (f ∈ B) := by
    rcases List.mem_append.mp (hQ _ hyQ) with h | h
    · exact absurd h hlB
    · exact List.mem_filter.mpr ⟨h, by simpa using hlB⟩
  have hq : SaidFirst (killR r l) ({ l with neg := false } :: saidOf r) [] :=
    ⟨(List.append_nil _).symm, fun l' hl' => by
      rcases List.mem_cons.mp hl' with rfl | hl'
      · rfl
      · exact saidOf_said l' hl', fun _ h => absurd h List.not_mem_nil, safe_killR l hs⟩
  have hd := deriveFrom_complete (Q := B ++ A) hq (σ := σ) hyD
    (fun l' hl' => List.mem_append_left _ ((hL _).mp (hsaid l' (List.mem_filter.mp hl').1
      (by simpa using (List.mem_filter.mp hl').2))))
    (fun _ h => absurd h List.not_mem_nil) hcmp
  have hm : (r.head, r.out.map (Join.ev σ)) ∈ killsSpec (ps.map Prod.fst) B A :=
    List.mem_flatMap.mpr ⟨(r, l), List.mem_flatMap.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hn⟩, rfl⟩⟩⟩,
      List.mem_filter.mpr ⟨hd, by simpa using (hL _).mp hhead⟩⟩
  rw [hk] at hm
  exact List.not_mem_nil hm

/-- Where A adds no fact B lacks of a fact type an aggregate reads: of what a population holding no more than B and A
holds, of each fact type an aggregate of the strata reads, L, the facts of B, holds all. -/
theorem noAggChange_of_new {S : CSchema} {B A L Q : List Fact} (ha : newOfSpec (aggReads S) B A = [])
    (hL : Same L B) (hQ : Sub Q (B ++ A)) : NoAggChange (strataA S) L Q := by
  intro p hp a hap l hl v hv
  have haS : a ∈ S.aggs := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hap).1
  refine (hL _).mpr ?_
  rcases List.mem_append.mp (hQ _ hv) with h | h
  · exact h
  · refine Classical.byContradiction fun hB => ?_
    have hm : (l.ft, v) ∈ newOfSpec (aggReads S) B A :=
      mem_newOfSpec.mpr ⟨List.mem_flatMap.mpr ⟨a, haS, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, h, hB⟩
    rw [ha] at hm
    exact List.not_mem_nil hm

/-- The rules' strata at the schema's levels, aggregates among them: the partition a write's closing runs in. -/
def rulesA (S : CSchema) : List (List Join.JRule) := (strataA S).map Prod.fst

theorem rule_of_rulesA {S : CSchema} {Rk : List Join.JRule} {r : Join.JRule} (hk : Rk ∈ rulesA S) (hr : r ∈ Rk) :
    r ∈ S.rules := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  exact (List.mem_filter.mp hr).1

/-- ⟨fact, rows⟩ to whether the rows hold the fact's row: member∘[tl∘1, 2]. -/
def holdsRowF : Form := .comp (.prim "member") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2))

theorem evF_holdsRowF (f : Fact) (rs : List (List String)) :
    evF holdsRowF (.q [f.obj, .q (rs.map row)]) = some (tv (decide (f.2 ∈ rs))) := by
  have h1 : evF (.comp (.prim "tl") (.sel 1)) (.q [f.obj, .q (rs.map row)]) = some (row f.2) := by
    rw [evF_comp, show evF (.sel 1) (.q [f.obj, .q (rs.map row)]) = some f.obj from rfl, Option.bind_some, Fact.obj,
      evF_prim, prim_tl]
    rfl
  rw [holdsRowF, evF_comp, evF_pair, h1, show evF (.sel 2) (.q [f.obj, .q (rs.map row)]) = some (.q (rs.map row))
    from rfl]
  simp only [Option.bind_some]
  rw [evF_prim, prim_member, any_beq_emb row beq_rows_eq]
  congr

/-- Over ⟨table, added facts⟩: the rows of a fact type's added facts that the table lacks (lacksF). -/
def rdN (ft : String) : Form := .comp lacksF (.pair (rdA ft) (rdT ft))

theorem ofType_filter (P : List Fact) (p : Fact → Bool) (ft : String) :
    ofType (P.filter p) ft = (ofType P ft).filter fun v => p (ft, v) := by
  simp only [ofType, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases h : f.1 = ft
  · have hf : f = (ft, f.2) := Prod.ext h rfl
    rw [hf]
    simp
  · have h' : (f.1 == ft) = false := by simpa using h
    simp [h']

theorem rdN_reads (L : Tbl) (A : List Fact) :
    Reads rdN (stT L A) (A.filter fun f => !decide (f ∈ tblFacts L)) := by
  intro ft
  have hp : evF (.pair (rdA ft) (rdT ft)) (stT L A) =
      some (.q [.q ((ofType A ft).map row), .q ((ofType (tblFacts L) ft).map row)]) := by
    rw [evF_pair, rdA_reads L A ft, rdT_reads L A ft]
    rfl
  rw [rdN, evF_comp, hp, Option.bind_some, ofType_filter,
    lacksF_emb_of row beq_rows_eq (ofType A ft) (ofType (tblFacts L) ft) (fun v => !decide ((ft, v) ∈ tblFacts L))
      (fun _ => congrArg (!·) (decide_eq_decide.mpr mem_ofType.symm))]

/-- Over ⟨table, added facts⟩: what the rule r derives, its denied leg l said and reading the added facts the table
lacks and its said legs reading the table and the added facts, of the facts the table holds; nothing where no added
fact is of l's fact type. -/
def killRF (r : Join.JRule) (l : Join.Leg) : Form :=
  .cond (.comp (anyOfF [l.ft]) (.sel 2))
    (.comp (.alpha (.sel 1)) (.comp (.filter holdsRowF)
      (.comp (.prim "distr") (.pair (JoinForm.compileFrom (killR r l) rdN rdS) (rdT r.head)))))
    (.const (.q []))

theorem killRF_correct (L : Tbl) (A : List Fact) (r : Join.JRule) (l : Join.Leg) :
    evF (killRF r l) (stT L A) = some (popObj (killRSpec (tblFacts L) A r l)) := by
  have hg : evF (.comp (anyOfF [l.ft]) (.sel 2)) (stT L A) = some (tv (A.any fun x => [l.ft].contains x.1)) := by
    rw [evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl, Option.bind_some, anyOfF_correct]
  cases h : A.any fun x => [l.ft].contains x.1
  · rw [h] at hg
    have hD : ofType (A.filter fun f => !decide (f ∈ tblFacts L)) l.ft = [] := by
      simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro f hf he
      simp only [List.any_eq_false, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at h
      exact h f (List.mem_filter.mp hf).1 he
    rw [killRF, evF_cond_F _ _ _ _ hg, evF_const, killRSpec,
      Join.deriveFrom_nil (l := { l with neg := false }) (ls := saidOf r) rfl rfl hD]
    rfl
  · rw [h] at hg
    have hj := JoinForm.compileFrom_correct (rdN_reads L A) (rdS_reads L A) (killR r l)
    have hhead : ∀ f ∈ Join.deriveFrom (tblFacts L ++ A) (A.filter fun f => !decide (f ∈ tblFacts L)) (killR r l),
        f.1 = r.head := fun f hf => deriveFrom_head (r := killR r l) hf
    rw [killRF, evF_cond_T _ _ _ _ hg, evF_comp, evF_comp, evF_comp, evF_pair, hj, rdT_reads L A r.head]
    simp only [Option.bind_some]
    rw [evF_prim, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
        intro y hy
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
        simp only [Function.comp_apply]
        rw [evF_holdsRowF]
        rfl)]
    simp only [Option.bind_some]
    rw [List.filter_map, evF_alpha, List.mapM_map,
      mapM_some (evF (.sel 1) ∘ (fun y => Obj.q [y, .q ((ofType (tblFacts L) r.head).map row)]) ∘ Fact.obj)
        Fact.obj _ (fun f _ => rfl)]
    simp only [Option.map_some, killRSpec, popObj]
    congr 3
    apply List.filter_congr
    intro f hf
    simp only [Function.comp_apply, evF_holdsRowF, holds_tv]
    have he : f = (r.head, f.2) := Prod.ext (hhead f hf) rfl
    have hm : f.2 ∈ ofType (tblFacts L) r.head ↔ f ∈ tblFacts L := by rw [mem_ofType, ← he]
    simp only [hm]

/-- Over ⟨table, added facts⟩: what each rule of the strata Rs, each of its denied legs reading the added facts the
table lacks, derives of the facts the table holds. -/
def killsF (Rs : List (List Join.JRule)) : Form := catF ((killPairs Rs).map fun p => killRF p.1 p.2)

theorem killsF_correct (L : Tbl) (A : List Fact) (Rs : List (List Join.JRule)) :
    evF (killsF Rs) (stT L A) = some (popObj (killsSpec Rs (tblFacts L) A)) := by
  have hc := cat_obj (stT L A)
    ((killPairs Rs).map fun p => (killRF p.1 p.2, (killRSpec (tblFacts L) A p.1 p.2).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hfv
      exact killRF_correct L A p.1 p.2)
  have hfs : ((killPairs Rs).map fun p => (killRF p.1 p.2, (killRSpec (tblFacts L) A p.1 p.2).map Fact.obj)).map
      Prod.fst = (killPairs Rs).map fun p => killRF p.1 p.2 := by simp [List.map_map, Function.comp_def]
  rw [hfs] at hc
  rw [killsF, hc, killsSpec]
  simp [popObj, List.flatMap_map, List.map_flatMap]

/-- A row to the fact of fact type t with that row: apndl∘[t̄, id]. -/
def factOfF (t : String) : Form := .comp (.prim "apndl") (.pair (.const (.a t)) (.prim "id"))

theorem evF_factOfF (t : String) (v : List String) : evF (factOfF t) (row v) = some (Fact.obj (t, v)) := by
  simp only [factOfF, evF_comp, evF_pair, evF_const, evF_prim, prim_id, Option.bind_some, row, prim_apndl, Fact.obj]

/-- Over ⟨table, added facts⟩: the added facts the table lacks, of the fact types fts. -/
def newOfF (fts : List String) : Form := catF (fts.map fun t => .comp (.alpha (factOfF t)) (rdN t))

theorem newOfF_correct (L : Tbl) (A : List Fact) (fts : List String) :
    evF (newOfF fts) (stT L A) = some (popObj (newOfSpec fts (tblFacts L) A)) := by
  have hc := cat_obj (stT L A) (fts.map fun t => (Form.comp (.alpha (factOfF t)) (rdN t),
      ((ofType (A.filter fun f => !decide (f ∈ tblFacts L)) t).map (t, ·)).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hfv
      rw [evF_comp, rdN_reads L A t, Option.bind_some, evF_alpha, List.mapM_map,
        mapM_some (evF (factOfF t) ∘ row) (fun v => Fact.obj (t, v)) _ (fun v _ => evF_factOfF t v)]
      simp [List.map_map, Function.comp_def])
  have hfs : (fts.map fun t => (Form.comp (.alpha (factOfF t)) (rdN t),
      ((ofType (A.filter fun f => !decide (f ∈ tblFacts L)) t).map (t, ·)).map Fact.obj)).map Prod.fst =
      fts.map fun t => Form.comp (.alpha (factOfF t)) (rdN t) := by simp [List.map_map, Function.comp_def]
  rw [hfs] at hc
  rw [newOfF, hc, newOfSpec]
  simp [popObj, List.flatMap_map, List.map_flatMap]

theorem rdN_noDedup (ft : String) : (rdN ft).usesDedup = false := rfl

theorem killRF_noDedup (r : Join.JRule) (l : Join.Leg) : (killRF r l).usesDedup = false := by
  simp [killRF, Form.usesDedup, anyOfF, holdsRowF, JoinForm.compileFrom_noDedup _ _ _ rdN_noDedup rdS_noDedup,
    rdT_noDedup]

theorem killsF_noDedup (Rs : List (List Join.JRule)) : (killsF Rs).usesDedup = false :=
  catF_noDedup _ (by intro f hf; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf; exact killRF_noDedup p.1 p.2)

theorem newOfF_noDedup (fts : List String) : (newOfF fts).usesDedup = false :=
  catF_noDedup _ (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    simp [Form.usesDedup, factOfF, rdN_noDedup])

/-- Over ⟨table, added facts⟩: both checks, ⟨kills, added facts of a fact type an aggregate reads⟩. -/
def checkF (S : CSchema) : Form := .pair (killsF (rulesA S)) (newOfF (aggReads S))

/-- What the checks answer over a table's facts B and the facts A a write's closing adds. -/
def checkSpec (S : CSchema) (B A : List Fact) : Obj :=
  .q [popObj (killsSpec (rulesA S) B A), popObj (newOfSpec (aggReads S) B A)]

theorem checkF_correct (S : CSchema) (L : Tbl) (A : List Fact) :
    evF (checkF S) (stT L A) = some (checkSpec S (tblFacts L) A) := by
  rw [checkF, evF_pair, killsF_correct, newOfF_correct]
  rfl

/-- Over ⟨⟨table, added facts⟩, input⟩: the judged commit or refusal and the checks. -/
def judgeF (S : CSchema) : Form := .pair (refuseDF S) (.comp (checkF S) (.sel 1))

theorem judgeF_noDedup (S : CSchema) : (judgeF S).usesDedup = false := by
  simp [judgeF, checkF, Form.usesDedup, refuseDF_noDedup S, killsF_noDedup, newOfF_noDedup]

/-- The judged write from what it adds, with its checks, over ⟨table, input⟩: the strata of rulesA closed from the
input over the table, then judged by refuseDF and checked by checkF over what that closing adds. -/
def judgeTV (S : CSchema) : V :=
  form "COMP" [(judgeF S).toV, form "CONS" [closeStrataTV (rulesA S), (Form.sel 2).toV]]

/-- What it answers over a table L and an input I: commitDSpec and checkSpec over what the closing adds. -/
def judgeTSpec (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  .q [commitDSpec S L (closeStrataT (rulesA S) (tblFacts L) I) I,
    checkSpec S (tblFacts L) (closeStrataT (rulesA S) (tblFacts L) I)]

/-- The judged write behind a check of places P: an input whose every fact fits one of them is judgeTV's, and any
other answers no facts, F and the facts that fit none, with both checks empty. -/
def placedJV (P : List (String × Nat)) (S : CSchema) : V :=
  form "COND" [(Form.comp (.prim "null") (unfitF P)).toV, judgeTV S,
    (listF [listF [.const (.q []), .const F, listF [unfitF P]], .const (.q [.q [], .q []])]).toV]

/-- What it answers over a table L and an input I: judgeTSpec where every fact of I fits one of places P, else no
facts, F and those that fit none, with both checks empty. -/
def placedJSpec (P : List (String × Nat)) (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  if (I.filter (!fitsB P ·)).isEmpty then judgeTSpec S L I
  else .q [.q [popObj [], F, .q [popObj (I.filter (!fitsB P ·))]], .q [.q [], .q []]]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The judged write with its checks, under the mu: lambda's evaluator, running judgeTV, answers judgeTSpec over any
table, wherever the table and the input hold a value at each position the mandatory constraints read. -/
theorem judgeT_mu (S : CSchema) (hS : WF S) (L : Tbl) (I : List Fact) (h : PosOn S.mcPos (tblFacts L ++ I)) :
    Den defs reg (judgeTV S) (stT L I).toV = some (judgeTSpec S L I).toV := by
  have hb := hd.base
  have hC := closeStrataTV_den (reg := reg) hd L (rulesA S) I
  have hPA := closeStrataT_posOn (Rs := rulesA S) (fun _ hk r hr => hS.1 r (rule_of_rulesA hk hr)) (tblFacts L)
    (A := I) fun f hf => h f (List.mem_append_right _ hf)
  rw [judgeTSpec]
  generalize closeStrataT (rulesA S) (tblFacts L) I = A at hC hPA ⊢
  have hPC : PosOn S.mcPos (tblFacts L ++ A) := posOn_append (fun f hf => h f (List.mem_append_left _ hf)) hPA
  have hJ : evF (judgeF S) (Obj.q [stT L A, popObj I]) =
      some (Obj.q [commitDSpec S L A I, checkSpec S (tblFacts L) A]) := by
    rw [judgeF, evF_pair, refuseD_correct S L A I hPC, evF_comp,
      show evF (.sel 1) (Obj.q [stT L A, popObj I]) = some (stT L A) from rfl]
    simp only [Option.bind_some]
    rw [checkF_correct]
    rfl
  rw [judgeTV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [hC, show (stT L I).toV = (Obj.q [tblObj L, popObj I]).toV from rfl,
    bridge_pure hd (.sel 2) rfl _ (popObj I) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.pure_def, Option.map_some]
  have hq : V.q #[(stT L A).toV, (popObj I).toV] = (Obj.q [stT L A, popObj I]).toV := by simp [Obj.toV, Obj.toVL]
  rw [hq, bridge_pure hd (judgeF S) (judgeF_noDedup S) _ _ hJ]

/-- Over places P each holding every position the mandatory constraints read of its fact type, and a table holding a
value at each of those positions, the mu answers the check of places, then the judged write with its checks, as
placedJSpec says. -/
theorem placedJ_mu (S : CSchema) (hS : WF S) (L : Tbl) (I : List Fact) (P : List (String × Nat))
    (hP : ∀ q ∈ P, ∀ m ∈ S.mcPos, m.1 = q.1 → m.2 < q.2) (hL : PosOn S.mcPos (tblFacts L)) :
    Den defs reg (placedJV P S) (stT L I).toV = some (placedJSpec P S L I).toV := by
  have hb := hd.base
  have hc : evF (.comp (.prim "null") (unfitF P)) (stT L I) = some (tv (I.filter (!fitsB P ·)).isEmpty) := by
    rw [evF_comp, evF_unfitF, popObj, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  rw [placedJV, Den_cond defs reg hb.cond, bridge_pure hd _ rfl _ _ hc]
  simp only [Option.bind_eq_bind, Option.bind_some, isT_toV, holds_tv, placedJSpec]
  cases he : (I.filter (!fitsB P ·)).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine bridge_pure hd _ rfl _ _ ?_
    simp [evF_listF, evF_const, evF_unfitF, popObj]
  · simp only [↓reduceIte]
    refine judgeT_mu hd S hS L I (posOn_append hL fun f hf p hp => ?_)
    have hfit : fitsB P f = true := by
      cases hc' : fitsB P f
      · have hm : f ∈ I.filter (!fitsB P ·) := List.mem_filter.mpr ⟨hf, by simp [hc']⟩
        rw [List.isEmpty_iff.mp he] at hm
        exact absurd hm List.not_mem_nil
      · rfl
    exact hP _ (of_decide_eq_true hfit) _ hp rfl

end mu

end Core
