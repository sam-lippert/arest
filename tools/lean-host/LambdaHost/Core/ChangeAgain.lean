import LambdaHost.Core.ChangeFolds

/-! # What gives a fact again, as a compile writes it -/
namespace Core.Change
open Mu Algebra JoinForm Agg
open Reach (Calc Steady meets_aggF)

/-! ## The groups of an aggregate that its own facts name -/

/-- The leg of what an aggregate concludes: its key, and at the value's place a variable of its own. -/
def headOf (a : ARule) : Join.Leg := ⟨a.head, (Reach.grouped a).out, false⟩

/-- An assignment with the variable that a rule does not use set to a value. -/
private def setNext (r : Join.JRule) (σ : Nat → String) (v : String) : Nat → String := fun i => if i = nextVar r then v else σ i

private theorem lt_next {r : Join.JRule} {i : Nat} (h : i ∈ Join.vars r.out ∨ ∃ l ∈ r.legs, i ∈ Join.vars l.args) : i < nextVar r := by
  refine Nat.lt_succ_of_le (le_maxL ?_)
  rcases h with h | ⟨l, hl, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, h⟩)

private theorem ev_next {r : Join.JRule} {σ : Nat → String} {v : String} {as : List Join.Arg} (h : ∀ i ∈ Join.vars as, i < nextVar r) :
    as.map (Join.ev (setNext r σ v)) = as.map (Join.ev σ) :=
  map_ev_congr fun i hi => by simp [setNext, Nat.ne_of_lt (h i hi)]

private theorem head_ev (a : ARule) (σ : Nat → String) :
    (headOf a).args.map (Join.ev σ) = a.place ((a.jr.out.map (Join.ev σ)).take a.nkey) (σ (nextVar a.jr)) := by
  simp [headOf, Reach.grouped, ARule.place, List.map_take, List.map_drop, Join.ev]

/-- From facts of the aggregate's own, its join finds the rows of the groups that they name, whatever value they say. -/
theorem grouped_rows {Q : List Fact} {a : ARule} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    {N : List Fact} {row : List String} :
    row ∈ (ofRows a).rows (Join.deriveFrom Q N (seedR a.jr (headOf a))) ↔ row ∈ a.rows Q ∧ ∃ v, (a.head, a.place (row.take a.nkey) v) ∈ N := by
  have hq : SaidFirst a.jr (saidOf a.jr) (negLegs a.jr) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
  have hm := fun x => (joinOrder_perm (saidOf a.jr).length (Join.vars (headOf a).args) (saidOf a.jr)).mem_iff (a := x)
  have leg : ∀ l, l ∈ saidOf a.jr ∨ l ∈ negLegs a.jr → ∀ i ∈ Join.vars l.args, i < nextVar a.jr := fun l hl i hi =>
    lt_next (.inr ⟨l, (hl.elim (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp h).1), hi⟩)
  have outs : ∀ i ∈ Join.vars a.jr.out, i < nextVar a.jr := fun i hi => lt_next (.inl hi)
  rw [ofRows_rows]
  constructor
  · rintro ⟨hf, len⟩
    obtain ⟨σ, hN, hsd, hdn, hcs, e⟩ := deriveFrom_sound (seedR_saidFirst (s := headOf a) hs rfl).1 (seedR_saidFirst (s := headOf a) hs rfl).2.1 negLegs_denied hf
    obtain rfl : row = a.jr.out.map (Join.ev σ) := congrArg Prod.snd e
    refine ⟨mem_ddS.mpr (List.mem_map.mpr ⟨(a.jr.head, _), (mem_derive_saidFirst hq _).mpr
      ⟨σ, fun l hl => hsd l ((hm l).mpr hl), fun l hl τ hτ => ?_, hcs, rfl⟩, rfl⟩), _, head_ev a σ ▸ hN⟩
    have := hdn l hl (setNext a.jr τ (σ (nextVar a.jr))) fun l'' hl'' i hi => by
      unfold setNext
      split
      · rename_i e; rw [e]
      · rename_i ne
        rcases List.mem_cons.mp hl'' with rfl | hl''
        · have : i ∈ Join.vars a.jr.out := by
            obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hi
            simp only [headOf, Reach.grouped, List.mem_append, List.mem_cons] at hb
            rcases hb with hb | rfl | hb
            · exact List.mem_filterMap.mpr ⟨b, List.mem_of_mem_take (List.mem_of_mem_take hb), e⟩
            · cases e; exact absurd rfl ne
            · exact List.mem_filterMap.mpr ⟨b, List.mem_of_mem_take (List.mem_of_mem_drop hb), e⟩
          obtain ⟨x, hx, hix⟩ := hs.1 i this
          exact hτ x hx i hix
        · exact hτ l'' ((hm l'').mp hl'') i hi
    rwa [ev_next (leg l (.inr hl))] at this
  · rintro ⟨hr, v, hv⟩
    obtain ⟨⟨h, row'⟩, hf, rfl⟩ := List.mem_map.mp (mem_ddS.mp hr)
    obtain ⟨σ, hsd, hdn, hcs, e⟩ := (mem_derive_saidFirst hq _).mp hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨?_, by simp⟩
    have keep : ∀ l ∈ saidOf a.jr, l.args.map (Join.ev (setNext a.jr σ v)) = l.args.map (Join.ev σ) := fun l hl => ev_next (leg l (.inl hl))
    have := deriveFrom_complete (Q := Q) (D := N) (q := seedR a.jr (headOf a)) (seedR_saidFirst (s := headOf a) hs rfl) (σ := setNext a.jr σ v)
      (by
        show (a.head, _) ∈ N
        rw [head_ev, ev_next outs]
        simpa [setNext] using hv)
      (fun l hl => by rw [keep l ((hm l).mp hl)]; exact hsd l ((hm l).mp hl))
      (fun l hl τ hτ => by
        refine hdn l hl τ fun l'' hl'' i hi => ?_
        rw [hτ l'' (List.mem_cons_of_mem _ ((hm l'').mpr hl'')) i hi]
        simp [setNext, Nat.ne_of_lt (leg l'' (.inl hl'') i hi)])
      (fun c hc => by
        have both := fun (b : Join.Arg) (hb : b ∈ [c.a, c.b]) => show Join.ev (setNext a.jr σ v) b = Join.ev σ b by
          cases b with
          | val s => rfl
          | var i =>
            obtain ⟨x, hx, hix⟩ := hs.2 c hc i (List.mem_filterMap.mpr ⟨_, hb, rfl⟩)
            simp [Join.ev, setNext, Nat.ne_of_lt (leg x (.inl hx) i hix)]
        rw [both c.a (by simp), both c.b (by simp)]
        exact hcs c hc)
    rw [show (seedR a.jr (headOf a)).out = a.jr.out from rfl, ev_next outs] at this
    exact this

/-- **Of facts asked again, an aggregate gives those that it concludes.** -/
theorem mem_grouped {Q : List Fact} {a : ARule} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    (sym : a.Sym) {N : List Fact} {x : Fact} :
    x ∈ N ∧ x ∈ (ofRows a).derive (Join.deriveFrom Q N (seedR a.jr (headOf a))) ↔ x ∈ N ∧ x ∈ a.derive Q := by
  have rows := fun row => grouped_rows (Q := Q) hs hsf (N := N) (row := row)
  generalize Join.deriveFrom Q N (seedR a.jr (headOf a)) = P at *
  have group : ∀ k v, (a.head, a.place k v) ∈ N → (x ∈ (ofRows a).facts P k ↔ x ∈ a.facts Q k) := fun k v hk => by
    rw [facts_foldOf, facts_foldOf]
    refine foldOf_perm (a := a) sym ((List.perm_ext_iff_of_nodup ((nodup_ddS _).sublist List.filter_sublist) ((nodup_ddS _).sublist List.filter_sublist)).mpr fun r => ?_)
    rw [List.mem_filter, List.mem_filter]
    refine ⟨fun h => ⟨((rows r).mp h.1).1, h.2⟩, fun h => ⟨(rows r).mpr ⟨h.1, v, ?_⟩, h.2⟩⟩
    rw [← of_decide_eq_true h.2]; exact hk
  refine and_congr_right fun hx => ?_
  rw [mem_derive, mem_derive]
  constructor
  · rintro ⟨k, hk, f⟩
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (mem_ddS.mp hk)
    obtain ⟨h1, v, h2⟩ := (rows row).mp hrow
    exact ⟨_, mem_ddS.mpr (List.mem_map.mpr ⟨row, h1, rfl⟩), (group _ v h2).mp f⟩
  · rintro ⟨k, hk, f⟩
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (mem_ddS.mp hk)
    obtain ⟨v, e⟩ := facts_place f
    exact ⟨_, mem_ddS.mpr (List.mem_map.mpr ⟨row, (rows row).mpr ⟨hrow, v, e ▸ hx⟩, rfl⟩), (group _ v (e ▸ hx)).mpr f⟩

/-! ## The definitions of a name, each where the item has it -/

section
variable {J : Calc} {D : Source} (here : Compiled D J) {k c : String} (h : (k, c) ∈ D.cells D.ix)
include here h

theorem again_stands : J.Std ("again " ++ c) (Core.catF ((partsAt c (D.agains D.ix)).map (·.form (D.askedAt k c).setting))) :=
  here _ (cell_item h) ⟨_, fun _ => _, _⟩ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- The levels that a fact of a name wakes: those of the parts that wait for it. -/
def Source.wakesAt (D : Source) (c : String) : List Nat :=
  ((((partsAt c (D.saids D.ix)).map (·.1) ++ (partsAt c (D.denieds D.ix)).map (·.1)).filter (4 ≤ ·)).map (· / 2)).eraseDups

theorem wakes_stands : J.Std ("wakes " ++ c) (.const (.q ((D.wakesAt c).map .n))) :=
  here _ (cell_item h) ⟨_, fun _ => _, _⟩ (List.mem_append_right _ List.mem_cons_self)

theorem own_stands : J.Std ("own " ++ c)
    (match D.ownAt k with | some n => .comp (.alpha (.pair (.const (.n n)) (.prim "id"))) (.sel 1) | none => .const (.q [])) :=
  here _ (cell_item h) ⟨_, fun _ => _, _⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem held_stands : J.Std ("held " ++ c) (Made.heldSaid k (heldAt D.setting k)) :=
  here _ (cell_item h) ⟨_, fun _ => _, _⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

end

/-! ## The definition, run -/

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact} (rd : Reader J D.asks X P read)
include hJ rd

/-- An aggregate's form from the facts that a leg names, under a setting that says of its join what the schema's does. -/
theorem foldF_run {E : Setting} {a : ARule} {seed : Join.Leg} (same : joinF E (seedR a.jr seed) = joinF D.setting (seedR a.jr seed))
    (mem : seedR a.jr seed ∈ D.joins) (wf : a.WF) {N : List Fact} (few : FewOf D.setting read N (seedR a.jr seed))
    (sums : (ofRows a).answers (joinAt D.setting read N (seedR a.jr seed)) = true) :
    J.R (foldF E a seed) (.q [popObj N, X]) (popObj ((ofRows a).derive (joinAt D.setting read N (seedR a.jr seed)))) := by
  unfold foldF
  rw [same]
  refine .comp hJ (joinF_run hJ rd (asks_mem mem) few) ?_
  exact hJ.toWay.evals _ (meets_aggF _ _)
    (aggF_correct (ofRows a) _ (by simpa [ARule.WF, ofRows] using wf) sums)

include here

/-- **What a write asks of the definitions of the facts in doubt: what gives them again.** -/
theorem again_run (wf : ∀ p ∈ D.folds, p.1.WF) {N : List Fact} (fewN : N.length < 2 ^ 61)
    (typed : ∀ f ∈ N, f.1 ∈ D.types) (at' : ∀ f ∈ N, Placed D.ix f)
    (few : ∀ q ∈ D.joins, ∀ N', N'.Sublist N → FewOf D.setting read N' q)
    (sums : ∀ p ∈ D.folds, ∀ N', N'.Sublist N → (ofRows p.1).answers (joinAt D.setting read N' (seedR p.1.jr (headOf p.1))) = true)
    {gives : Form → List Fact → List Fact} (given : ∀ p ∈ D.given, ∀ N', N'.Sublist N → J.R p.2 (.q [popObj N', X]) (popObj (gives p.2 N'))) :
    J.R (callF (D.apart.map (·.1)) "again ") (.q [popObj N, X])
      (popObj (spoken (fun f => "again " ++ cellOf D.ix f) "again " (D.agains D.ix) (fun a N => a.says (joinAt D.setting read) gives N) N)) := by
  refine spoken_run hJ fewN at' fun f hf => ?_
  have cell := cell_of (typed f hf) (at' f hf)
  refine hJ.said (again_stands here cell) ?_
  have sub : (under (fun f => "again " ++ cellOf D.ix f) N ("again " ++ cellOf D.ix f)).Sublist N := List.filter_sublist
  refine catF_run hJ (fun a : Part => a.form (D.askedAt f.1 (cellOf D.ix f)).setting) (fun a => a.says (joinAt D.setting read) gives _) _ fun a ha => ?_
  have reads : ∀ ft ∈ a.reads, ft ∈ D.readsAt f.1 (cellOf D.ix f) := fun ft h =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, h⟩))
  obtain ⟨⟨c, a⟩, h, rfl⟩ := List.mem_map.mp ha
  obtain ⟨h, _⟩ := List.mem_filter.mp h
  simp only [Source.agains, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨p, hp, _, _, e⟩ | ⟨r, hr, h⟩) | ⟨p, hp, e⟩
  · cases e
    have mem : seedR p.1.jr (headOf p.1) ∈ D.joins :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    refine .comp hJ (.pair hJ (.pure hJ (f := .sel 1) rfl rfl) (foldF_run hJ rd (join_same fun l hl => reads _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
      mem (wf p hp) (few _ mem _ sub) (sums p hp _ sub))) ?_
    exact minus_run hJ (.pure hJ rfl rfl) (minus_run hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl))
  · split at h
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨s, only, st⟩ : ∃ s only, (s, r, only) ∈ D.staged :=
        ⟨_, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))⟩
      have mem : heldR r ∈ D.joins := List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, st, List.mem_append_left _ List.mem_cons_self⟩)
      show J.R (joinF _ (heldR r)) _ _
      rw [join_same fun l hl => reads _ (List.mem_map.mpr ⟨l, hl, rfl⟩)]
      exact joinF_run hJ rd (asks_mem mem) (few _ mem _ sub)
    · cases h
  · cases e
    exact given p hp _ sub

end

/-! ## What it says -/

section
variable {D : Source} (ord : D.Ordered) {P : List Fact} {join : List Fact → Join.JRule → List Fact}
  (joined : ∀ N q x, x ∈ join N q ↔ x ∈ Join.deriveFrom P N q)
include ord joined

/-- **Of the facts asked, those come again that are given, that an aggregate concludes or that a rule does.** -/
theorem mem_spokenAgain {gives : Form → List Fact → List Fact} {By : Form → Fact → Prop} {N : List Fact} (at' : ∀ x ∈ N, Placed D.ix x)
    (given : ∀ p ∈ D.given, ∀ N', (∀ f ∈ N', f ∈ N) → ∀ x, x ∈ gives p.2 N' ↔ x ∈ N' ∧ By p.2 x) {p : String} {x : Fact} :
    x ∈ spoken (fun f => p ++ cellOf D.ix f) p (D.agains D.ix) (fun a N => a.says join gives N) N ↔
      x ∈ N ∧ ((∃ f, (cellOf D.ix x, f) ∈ D.given ∧ By f x) ∨ (∃ p ∈ D.folds, x ∈ p.1.derive P) ∨
        ∃ r ∈ D.S.rules, Join.Safe { r with legs := saidOf r } ∧ x ∈ Join.derive P r) := by
  rw [mem_spoken (W := fun a f x => x = f ∧ match a with
    | .groups a _ => x ∈ a.derive P
    | .joins q _ => x ∈ Join.deriveFrom P [x] q
    | .given f => By f x
    | _ => False)]
  · constructor
    · rintro ⟨f, hf, ⟨c, a⟩, h, e, rfl, w⟩
      have ec : c = cellOf D.ix x := String.append_right_inj _ |>.mp e
      refine ⟨hf, ?_⟩
      simp only [Source.agains, List.mem_append, List.mem_flatMap, List.mem_map] at h
      rcases h with (⟨p, hp, _, _, e'⟩ | ⟨r, hr, h⟩) | ⟨p, hp, e'⟩
      · cases e'; exact .inr (.inl ⟨p, hp, w⟩)
      · split at h
        · rename_i s
          obtain ⟨_, _, e'⟩ := List.mem_map.mp h
          cases e'
          have s := (Join.safeB_iff _).mp s
          exact .inr (.inr ⟨r, hr, s, ((mem_heldR (ord.first.1 r hr) s x).mp w).1⟩)
        · cases h
      · cases e'; exact .inl ⟨p.2, ec ▸ hp, w⟩
    · rintro ⟨hx, h⟩
      refine ⟨x, hx, ?_⟩
      rcases h with ⟨f, h, w⟩ | ⟨p, hp, w⟩ | ⟨r, hr, s, w⟩
      · exact ⟨(cellOf D.ix x, .given f), List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩), rfl, rfl, w⟩
      · obtain ⟨σ, e, _⟩ := Reach.aggregated w
        have e : x = ((headOf p.1).ft, (headOf p.1).args.map (Join.ev σ)) := e
        refine ⟨(cellOf D.ix x, .groups p.1 (headOf p.1)), List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp,
          List.mem_map.mpr ⟨_, ?_, rfl⟩⟩)), rfl, rfl, w⟩
        rw [e]
        exact cellOf_leg (fun _ h => h) (e ▸ at' x hx)
      · obtain ⟨σ, _, e⟩ := (mem_derive_fires (ord.first.1 r hr)).mp w
        have e : x = (r.head, r.out.map (Join.ev σ)) := e
        refine ⟨(cellOf D.ix x, .joins (heldR r) none), List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩)), rfl, rfl,
          (mem_heldR (ord.first.1 r hr) s x).mpr ⟨w, List.mem_singleton.mpr rfl⟩⟩
        rw [ite_eq_left ((Join.safeB_iff _).mpr s)]
        refine List.mem_map.mpr ⟨_, ?_, rfl⟩
        rw [e]
        exact cellOf_leg (l := ⟨r.head, r.out, false⟩) (fun _ h => h) (e ▸ at' x hx)
  · rintro ⟨c, a⟩ h N' sub x
    simp only [Source.agains, List.mem_append, List.mem_flatMap, List.mem_map] at h
    have one : ∀ {Z : Prop}, (∃ f ∈ N', x = f ∧ Z) ↔ x ∈ N' ∧ Z := ⟨fun ⟨_, h, e, z⟩ => ⟨e ▸ h, z⟩, fun ⟨h, z⟩ => ⟨x, h, rfl, z⟩⟩
    rcases h with (⟨p, hp, _, _, e⟩ | ⟨r, hr, h⟩) | ⟨p, hp, e⟩
    · cases e
      rw [one, ← mem_grouped (ord.safe p hp) (ord.first.2 p hp) (ord.sym p hp)]
      have same := derive_join (a := p.1) (ord.sym p hp) (fun f => joined N' (seedR p.1.jr (headOf p.1)) f) x
      simp only [Part.says, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Classical.not_not]
      exact and_congr_right fun h => ⟨fun k => same.mp (k h), fun k _ => same.mpr k⟩
    · split at h
      · rename_i s
        obtain ⟨_, _, e⟩ := List.mem_map.mp h
        cases e
        have s := (Join.safeB_iff _).mp s
        rw [one]
        show x ∈ join N' (heldR r) ↔ x ∈ N' ∧ x ∈ Join.deriveFrom P [x] (heldR r)
        rw [joined, mem_heldR (ord.first.1 r hr) s, mem_heldR (ord.first.1 r hr) s]
        simp [and_comm]
      · cases h
    · cases e
      rw [one]
      exact given p hp N' sub x

end

end Core.Change
