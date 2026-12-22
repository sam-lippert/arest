import LambdaHost.Core.Stands

/-! # The model with defaults, and what was entered read back from it

The reading of a default is an ordinary schema. What is entered of a fact type with a default is held under a name of
its own (mark), a rule of the fact type denies an entered fact at each key, and what is entered stands (marked). Closing
that schema reaches the population that stands over what was entered (defaultModel_stands).

What was entered is read back from the model and the rules, with no record beside them: a fact the rules do not give,
or give another value beside at a key, was entered, and the others are defaults (isDefault). Closing what is read back
reaches the model again, wherever the keys hold and no default depends on itself (readBack_exact). -/
namespace Core
open Finiteness

/-! ### An entered value denies a default -/

/-- One more than any variable of the rule. -/
def nextVar (r : Join.JRule) : Nat := maxL (Join.vars r.out ++ r.legs.flatMap fun l => Join.vars l.args) + 1

/-- A denied leg's arguments at the key K, from the position p on: the consequent's at K's roles, and at each other role
a variable of its own. -/
def keyArgs (K : List Nat) (base : Nat) : Nat → List Join.Arg → List Join.Arg
  | _, [] => []
  | p, a :: as => (if K.contains p then a else .var (base + p)) :: keyArgs K base (p + 1) as

/-- No fact entered of the fact type agrees with the rule's consequent at the key K. -/
def holdLeg (d : Dflt) (r : Join.JRule) (K : List Nat) : Join.Leg :=
  { ft := d.mark, args := keyArgs K (nextVar r) 0 r.out, neg := true }

/-- A rule of a fact type with a default gives its value where none is entered at any key. -/
def yield (D : List Dflt) (r : Join.JRule) : Join.JRule :=
  match D.find? (·.ft == r.head) with
  | some d => { r with legs := r.legs ++ d.keys.map (holdLeg d r) }
  | none => r

/-- What is entered of a fact type stands. -/
def standRule (d : Dflt) : Join.JRule :=
  { head := d.ft, out := (List.range d.n).map .var, legs := [{ ft := d.mark, args := (List.range d.n).map .var }] }

/-- The schema with its defaults denied by what is entered. -/
def marked (S : CSchema) (D : List Dflt) : CSchema := { S with rules := S.rules.map (yield D) ++ D.map standRule }

/-- An entered fact under the name it closes under. -/
def mark (D : List Dflt) (f : Fact) : Fact :=
  match D.find? (·.ft == f.1) with
  | some d => (d.mark, f.2)
  | none => f

def isMark (D : List Dflt) (k : String) : Bool := D.any (·.mark == k)

/-- The model of the entered facts where a rule of a fact type with a default gives its value only where none is
entered. -/
def defaultModel (S : CSchema) (D : List Dflt) (P : List Fact) : List Fact :=
  (modelSpec (marked S D) (P.map (mark D))).filter fun f => !isMark D f.1

/-- The names entered facts close under are each one fact type's and no fact type of the schema's; and each rule of a
fact type with a default says a value for each of its roles, and no aggregate derives it. -/
structure Fresh (S : CSchema) (D : List Dflt) : Prop where
  once : ∀ d ∈ D, ∀ d' ∈ D, d.ft = d'.ft → d = d'
  apart : ∀ d ∈ D, ∀ d' ∈ D, d.mark = d'.mark → d = d'
  other : ∀ d ∈ D, ∀ d' ∈ D, d.mark ≠ d'.ft
  free : ∀ d ∈ D, ∀ r ∈ S.lv, r.head ≠ d.mark ∧ ∀ l ∈ r.legs, l.ft ≠ d.mark
  arity : ∀ d ∈ D, ∀ r ∈ S.rules, r.head = d.ft → r.out.length = d.n
  rules : ∀ d ∈ D, ∀ a ∈ S.aggs, a.head ≠ d.ft

/-- Facts none of which is under such a name, each of a fact type with a default holding a value for each role. -/
def Entries (D : List Dflt) (P : List Fact) : Prop :=
  ∀ f ∈ P, ∀ d ∈ D, f.1 ≠ d.mark ∧ (f.1 = d.ft → f.2.length = d.n)

/-! ### Matching a denied leg -/

/-- An argument an assignment gives the value v matches v alone, binding nothing. -/
theorem matchArg_bound {e : Join.Env} {a : Join.Arg} {v : String} (h : Join.inst e a = some v) (w : String) :
    Join.matchArg e a w = if v = w then some e else none := by
  cases a with
  | var i => simp only [Join.matchArg, show e.lookup i = some v from h]
  | val c => simp only [Join.inst, Option.some.injEq] at h; simp only [Join.matchArg, h]

/-- The denied leg at the key K matches exactly the facts with a value for each role that agree at K's roles with the
values the assignment gives the consequent. -/
theorem match_key {K : List Nat} {base : Nat} : ∀ (as : List Join.Arg) (p : Nat) (e : Join.Env) (vs ws : List String),
    as.mapM (Join.inst e) = some vs → (∀ i, base + p ≤ i → e.lookup i = none) →
    ((Join.matchArgs e (keyArgs K base p as) ws).isSome = true ↔
      ws.length = as.length ∧ ∀ i < as.length, K.contains (p + i) = true → ws[i]? = vs[i]?)
  | [], p, e, vs, ws, hv, _ => by
    cases ws <;> simp [keyArgs, Join.matchArgs]
  | a :: as, p, e, vs, ws, hv, hf => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at hv
    cases h1 : Join.inst e a with
    | none => rw [h1] at hv; simp at hv
    | some v =>
      cases h2 : as.mapM (Join.inst e) with
      | none => rw [h1, h2] at hv; simp at hv
      | some vs' =>
        rw [h1, h2] at hv
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hv
        subst hv
        cases ws with
        | nil => simp [keyArgs, Join.matchArgs]
        | cons w ws =>
          have shift : (∀ i < (a :: as).length, K.contains (p + i) = true → (w :: ws)[i]? = (v :: vs')[i]?) ↔
              (K.contains p = true → w = v) ∧ ∀ i < as.length, K.contains (p + 1 + i) = true → ws[i]? = vs'[i]? := by
            constructor
            · intro h
              refine ⟨fun hk => by simpa using h 0 (by simp) (by simpa using hk), fun i hi hk => ?_⟩
              have := h (i + 1) (by simp only [List.length_cons]; omega)
                (by rw [show p + (i + 1) = p + 1 + i by omega]; exact hk)
              simpa using this
            · rintro ⟨h0, h⟩ i hi hk
              cases i with
              | zero => simpa using h0 (by simpa using hk)
              | succ i =>
                have := h i (by simp only [List.length_cons] at hi; omega)
                  (by rw [show p + 1 + i = p + (i + 1) by omega]; exact hk)
                simpa using this
          rw [shift]
          simp only [keyArgs, Join.matchArgs, List.length_cons, Nat.add_right_cancel_iff]
          by_cases hk : K.contains p = true
          · simp only [hk, ↓reduceIte, forall_const]
            rw [matchArg_bound h1]
            by_cases hvw : v = w
            · simp only [hvw, ↓reduceIte, Option.bind_some]
              rw [match_key as (p + 1) e vs' ws h2 fun i hi => hf i (by omega)]
              simp
            · simp only [hvw, ↓reduceIte, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
              rintro ⟨-, h, -⟩
              exact hvw h.symm
          · simp only [hk, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
            have hn := hf (base + p) (Nat.le_refl _)
            simp only [Join.matchArg, hn, Option.bind_some]
            exact match_key as (p + 1) ((base + p, w) :: e) vs' ws
              (Join.mapM_inst_ext (Join.ext_cons hn) h2) fun i hi => by
              rw [Join.lookup_cons]
              have : i ≠ base + p := by omega
              simp only [this, ↓reduceIte]
              exact hf i (by omega)

/-- What a rule's legs bind is among their variables. -/
theorem fold_binds {P : List Fact} {B : Nat → Prop} : ∀ (legs : List Join.Leg) (E : List Join.Env),
    (∀ l ∈ legs, ∀ i ∈ Join.vars l.args, B i) → (∀ e ∈ E, Join.BindsIn B e) →
    ∀ e ∈ legs.foldl (Join.step P) E, Join.BindsIn B e
  | [], _, _, hE, e, he => hE e he
  | l :: ls, E, hl, hE, e, he => by
    refine fold_binds ls (Join.step P E l) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun e1 h1 => ?_) e he
    cases hn : l.neg with
    | true =>
      simp only [Join.step, hn, ↓reduceIte, List.mem_filter] at h1
      exact hE e1 h1.1
    | false =>
      obtain ⟨e0, h0, v, -, hm⟩ := (Join.mem_step_pos hn).mp h1
      exact Join.matchArgs_bindsIn hm (hE e0 h0) (hl l List.mem_cons_self)

theorem agreeB_iff_lt {K : List Nat} {x y : List String} {n : Nat} (hx : x.length = n) (hy : y.length = n) :
    agreeB K x y = true ↔ ∀ i < n, K.contains i = true → x[i]? = y[i]? := by
  rw [agreeB_iff]
  constructor
  · intro h i _ hk
    exact h i (by simpa using hk)
  · intro h i hi
    by_cases hn : i < n
    · exact h i hn (by simpa using hi)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A rule that yields to what is entered derives what the rule does, save each fact with which an entered one agrees at
a key. -/
theorem mem_derive_yield {D : List Dflt} {r : Join.JRule} {d : Dflt} (hd : D.find? (·.ft == r.head) = some d)
    {Q : List Fact} (hQ : ∀ w, (d.mark, w) ∈ Q → w.length = r.out.length) {f : Fact} :
    f ∈ Join.derive Q (yield D r) ↔
      f ∈ Join.derive Q r ∧ ∀ K ∈ d.keys, ∀ w, (d.mark, w) ∈ Q → agreeB K w f.2 = false := by
  have hy : yield D r = { r with legs := r.legs ++ d.keys.map (holdLeg d r) } := by simp only [yield, hd]
  have henv : Join.envsOf Q (yield D r).legs = (Join.envsOf Q r.legs).filter fun e =>
      (d.keys.map (holdLeg d r)).all fun l => (ofType Q l.ft).all fun v => (Join.matchArgs e l.args v).isNone := by
    rw [hy]
    simp only [Join.envsOf, List.foldl_append]
    exact Join.fold_denied _ _ fun l hl => by
      obtain ⟨K, -, rfl⟩ := List.mem_map.mp hl
      rfl
  have hout : (yield D r).out = r.out := by rw [hy]
  have hhead : (yield D r).head = r.head := by rw [hy]
  have hcmps : (yield D r).cmps = r.cmps := by rw [hy]
  -- an assignment the legs leave binds only the rule's own variables
  have hfree : ∀ e ∈ Join.envsOf Q r.legs, ∀ i, nextVar r + 0 ≤ i → e.lookup i = none := fun e he i hi => by
    cases h : e.lookup i with
    | none => rfl
    | some w =>
      exfalso
      have hb := fold_binds (P := Q) (B := fun i => i < nextVar r) r.legs [[]] (fun l hl j hj => by
        refine Nat.lt_succ_of_le (le_maxL ?_)
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, hj⟩))
        (fun e0 h0 j w hj => by rw [List.mem_singleton.mp h0] at hj; simp at hj) e he i w h
      omega
  -- under an assignment that gives the consequent, the denied legs hold where no entered fact agrees at a key
  have hall : ∀ e ∈ Join.envsOf Q r.legs, ∀ vs, r.out.mapM (Join.inst e) = some vs →
      (((d.keys.map (holdLeg d r)).all fun l => (ofType Q l.ft).all fun v =>
        (Join.matchArgs e l.args v).isNone) = true ↔
        ∀ K ∈ d.keys, ∀ w, (d.mark, w) ∈ Q → agreeB K w vs = false) := fun e he vs hvs => by
    have hlen : vs.length = r.out.length := JoinForm.mapM_length hvs
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun w => ?_
    rw [show (holdLeg d r K).ft = d.mark from rfl, mem_ofType]
    refine forall_congr' fun hw => ?_
    have hm := match_key (K := K) (base := nextVar r) r.out 0 e vs w hvs (hfree e he)
    simp only [Nat.zero_add] at hm
    rw [← Option.not_isSome, Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, agreeB_iff_lt (hQ w hw) hlen]
    exact not_congr (hm.trans ⟨And.right, fun h => ⟨hQ w hw, h⟩⟩)
  simp only [Join.derive, List.mem_filterMap]
  rw [henv, hout, hhead, hcmps]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hb⟩, hf⟩
    refine ⟨⟨e, he, hf⟩, ?_⟩
    split at hf
    · obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact (hall e he vs hvs).mp hb
    · cases hf
  · rintro ⟨⟨e, he, hf⟩, hk⟩
    refine ⟨e, ⟨he, ?_⟩, hf⟩
    split at hf
    · obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact (hall e he vs hvs).mpr hk
    · cases hf

/-- What is entered stands: the rule gives each fact of the fact type entered with a value for each role. -/
theorem mem_derive_stand {d : Dflt} {Q : List Fact} {f : Fact} :
    f ∈ Join.derive Q (standRule d) ↔ f.1 = d.ft ∧ (d.mark, f.2) ∈ Q ∧ f.2.length = d.n := by
  have hs : Join.Safe (standRule d) := (Join.safeB_iff _).mp (by simp [Join.safeB, standRule])
  rw [Join.mem_derive (r := standRule d) (by intro l hl; simp only [standRule, List.mem_singleton] at hl; rw [hl]) hs]
  simp only [standRule, List.mem_singleton, forall_eq, List.map_map, List.not_mem_nil, false_implies, implies_true,
    true_and]
  constructor
  · rintro ⟨σ, h, rfl⟩
    exact ⟨rfl, h, by simp⟩
  · rintro ⟨h1, h2, h3⟩
    have hv : (List.range d.n).map (Join.ev (fun i => f.2[i]?.getD "") ∘ Join.Arg.var) = f.2 := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < d.n
      · simp [List.getElem?_map, List.getElem?_range hi, Join.ev, List.getElem?_eq_getElem (h3 ▸ hi)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    exact ⟨fun i => f.2[i]?.getD "", by rw [hv]; exact h2, by rw [hv, ← h1]⟩

theorem find_dflt {S : CSchema} {D : List Dflt} (hf : Fresh S D) {d : Dflt} (hd : d ∈ D) {k : String}
    (hk : k = d.ft) : D.find? (·.ft == k) = some d := by
  subst hk
  cases h : D.find? (·.ft == d.ft) with
  | none => exact absurd (List.find?_eq_none.mp h d hd) (by simp)
  | some d' =>
    have he := List.find?_some h
    simp only [beq_iff_eq] at he
    rw [hf.once d' (List.mem_of_find?_eq_some h) d hd he]

theorem mark_dflt {S : CSchema} {D : List Dflt} (hf : Fresh S D) {d : Dflt} (hd : d ∈ D) {f : Fact}
    (hk : f.1 = d.ft) : mark D f = (d.mark, f.2) := by simp only [mark, find_dflt hf hd hk]

theorem mark_other {D : List Dflt} {f : Fact} (h : ∀ d ∈ D, f.1 ≠ d.ft) : mark D f = f := by
  have : D.find? (·.ft == f.1) = none := List.find?_eq_none.mpr fun d hd => by simpa using fun he => h d hd he.symm
  simp only [mark, this]

theorem isMark_iff {D : List Dflt} {k : String} : isMark D k = true ↔ ∃ d ∈ D, d.mark = k := by
  simp [isMark, List.any_eq_true]

theorem yield_head (D : List Dflt) (r : Join.JRule) : (yield D r).head = r.head := by
  simp only [yield]; split <;> rfl

theorem yield_other {D : List Dflt} {r : Join.JRule} (h : ∀ d ∈ D, r.head ≠ d.ft) : yield D r = r := by
  have : D.find? (·.ft == r.head) = none := List.find?_eq_none.mpr fun d hd => by simpa using fun he => h d hd he.symm
  simp only [yield, this]

theorem yield_legs {D : List Dflt} {r : Join.JRule} {l : Join.Leg} (h : l ∈ r.legs) : l ∈ (yield D r).legs := by
  simp only [yield]; split
  · exact List.mem_append_left _ h
  · exact h

theorem mem_marked {S : CSchema} {D : List Dflt} {r' : Join.JRule} :
    r' ∈ (marked S D).rules ↔ (∃ r ∈ S.rules, yield D r = r') ∨ ∃ d ∈ D, standRule d = r' := by
  simp [marked, List.mem_append, List.mem_map]

section
variable {S : CSchema} {D : List Dflt} {P : List Fact}

/-- The facts the marked schema's model holds under a name of D's are those entered of its fact type. -/
theorem mem_marks (hf : Fresh S D) (hP : Entries D P) (hst : Stratified (marked S D).lv) {d : Dflt} (hd : d ∈ D)
    {w : List String} : (d.mark, w) ∈ modelSpec (marked S D) (P.map (mark D)) ↔ (d.ft, w) ∈ P := by
  have hM := modelSpec_stands hst (P.map (mark D))
  constructor
  · intro h
    generalize hg : (d.mark, w) = g at h
    cases hM.least _ h with
    | entered h =>
      obtain ⟨f, hfP, he⟩ := List.mem_map.mp h
      by_cases hk : ∃ d' ∈ D, f.1 = d'.ft
      · obtain ⟨d', hd', hk⟩ := hk
        rw [mark_dflt hf hd' hk, ← hg, Prod.mk.injEq] at he
        have := hf.apart d' hd' d hd he.1
        subst this
        rw [← hk, ← he.2]
        exact hfP
      · rw [mark_other fun d' hd' hk' => hk ⟨d', hd', hk'⟩] at he
        exact absurd (by rw [he, ← hg]) (hP f hfP d hd).1
    | @rule r' _ Q hr _ _ _ hfd _ =>
      obtain ⟨he, -⟩ := derive_shape hfd
      rw [← hg] at he
      exfalso
      rcases mem_marked.mp hr with ⟨r, hrS, rfl⟩ | ⟨d', hd', rfl⟩
      · rw [yield_head] at he
        exact (hf.free d hd r (rule_lv hrS)).1 he.symm
      · exact hf.other d hd d' hd' he
    | @agg a _ ha hfd =>
      have he := Agg.derive_head hfd
      rw [← hg] at he
      exact absurd he.symm (hf.free d hd a.stand (stand_lv (S := S) ha)).1
  · intro h
    have := hM.base _ (List.mem_map_of_mem (f := mark D) h)
    rwa [mark_dflt hf hd rfl] at this

/-- The model with defaults and the marked schema's hold the same facts of each fact type but the names of D's. -/
theorem mem_defaultModel {f : Fact} (h : ∀ d ∈ D, d.mark ≠ f.1) :
    f ∈ defaultModel S D P ↔ f ∈ modelSpec (marked S D) (P.map (mark D)) := by
  have : isMark D f.1 = false := by
    rw [← Bool.not_eq_true, isMark_iff]
    rintro ⟨d, hd, he⟩
    exact h d hd he
  simp [defaultModel, List.mem_filter, this]

theorem ofType_defaultModel {g : String} (h : ∀ d ∈ D, d.mark ≠ g) :
    ofType (defaultModel S D P) g = ofType (modelSpec (marked S D) (P.map (mark D))) g := by
  simp only [ofType, defaultModel, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases hg : f.1 = g
  · have : isMark D f.1 = false := by
      rw [← Bool.not_eq_true, isMark_iff]
      rintro ⟨d, hd, he⟩
      exact h d hd (he.trans hg)
    simp [this]
  · have : (f.1 == g) = false := by simpa using hg
    simp [this]

/-- The marked schema's model, its entered facts' own names dropped, is the model where a rule of a fact type with a
default gives its value only where none is entered. -/
theorem defaultModel_stands (hf : Fresh S D) (hP : Entries D P) (hst : Stratified (marked S D).lv) :
    Stands S D P (defaultModel S D P) := by
  have hM := modelSpec_stands hst (P.map (mark D))
  have hmarks := fun {d} hd {w} => mem_marks (w := w) hf hP hst (d := d) hd
  have hkeep := @mem_defaultModel S D P
  have hty := @ofType_defaultModel S D P
  have hfree : ∀ f ∈ defaultModel S D P, (!isMark D f.1) = true := fun f h => (List.mem_filter.mp h).2
  generalize hN : modelSpec (marked S D) (P.map (mark D)) = N at *
  generalize defaultModel S D P = M at *
  have nofree : ∀ r ∈ S.lv, ∀ l ∈ r.legs, ∀ d ∈ D, d.mark ≠ l.ft := fun r hr l hl d hd he =>
    (hf.free d hd r hr).2 l hl he.symm
  have nohead : ∀ r ∈ S.lv, ∀ d ∈ D, d.mark ≠ r.head := fun r hr d hd he => (hf.free d hd r hr).1 he.symm
  have closed : ∀ r ∈ (marked S D).rules, ∀ f ∈ Join.derive N r, f ∈ N := fun r hr f hfd =>
    (hM.rules r hr f hfd).resolve_right fun ⟨_, hd, _⟩ => by cases hd
  have same : ∀ r ∈ S.rules, ∀ f, f ∈ Join.derive M r ↔ f ∈ Join.derive N r := fun r hr f => by
    rw [Join.derive_congr fun l hl => hty (nofree r (rule_lv hr) l hl)]
  have aggs : ∀ a ∈ S.aggs, a.derive M = a.derive N := fun a ha =>
    (agg_congr (Join.derive_congr fun l hl => by
      have hl' : ({ l with neg := true } : Join.Leg) ∈ a.stand.legs := by
        simp only [Agg.ARule.stand, List.mem_map]; exact ⟨l, hl, rfl⟩
      exact hty (nofree a.stand (stand_lv ha) { l with neg := true } hl'))).1
  have long : ∀ {r d}, r ∈ S.rules → d ∈ D → r.head = d.ft → ∀ w, (d.mark, w) ∈ N → w.length = r.out.length :=
    fun hr hd he w hw => by
      rw [hf.arity _ hd _ hr he]
      exact (hP _ ((hmarks hd).mp hw) _ hd).2 rfl
  refine ⟨fun f h => ?_, fun r hr f hfd => ?_, fun a ha f hfd => ?_, fun f h => ?_⟩
  · -- what is entered stands
    by_cases hk : ∃ d ∈ D, f.1 = d.ft
    · obtain ⟨d, hd, hk⟩ := hk
      have h1 : (d.mark, f.2) ∈ N := (hmarks hd).mpr (by rw [← hk]; exact h)
      have h2 : f ∈ N := closed (standRule d) (mem_marked.mpr (Or.inr ⟨d, hd, rfl⟩)) f
        (mem_derive_stand.mpr ⟨hk, h1, (hP f h d hd).2 hk⟩)
      exact (hkeep fun d' hd' he => hf.other d' hd' d hd (he.trans hk)).mpr h2
    · refine (hkeep fun d hd he => (hP f h d hd).1 he.symm).mpr ?_
      have := hM.base _ (List.mem_map_of_mem (f := mark D) h)
      rwa [mark_other fun d hd hk' => hk ⟨d, hd, hk'⟩] at this
  · -- a rule gives its value, or an entered fact holds the place
    obtain ⟨hh, -⟩ := derive_shape hfd
    have hfN := (same r hr f).mp hfd
    have keep : f ∈ N → f ∈ M := (hkeep fun d hd he => nohead r (rule_lv hr) d hd (he.trans hh)).mpr
    by_cases hk : ∃ d ∈ D, r.head = d.ft
    · obtain ⟨d, hd, hk⟩ := hk
      by_cases held : ∃ K ∈ d.keys, ∃ w, (d.mark, w) ∈ N ∧ agreeB K w f.2 = true
      · obtain ⟨K, hK, w, hw, ha⟩ := held
        exact Or.inr ⟨d, hd, (hh.trans hk).symm, K, hK, (d.ft, w), (hmarks hd).mp hw, rfl, ha⟩
      · refine Or.inl (keep (closed (yield D r) (mem_marked.mpr (Or.inl ⟨r, hr, rfl⟩)) f
          ((mem_derive_yield (find_dflt hf hd hk) (long hr hd hk)).mpr ⟨hfN, fun K hK w hw => ?_⟩)))
        exact Bool.eq_false_iff.mpr fun ha => held ⟨K, hK, w, hw, ha⟩
    · refine Or.inl (keep (closed (yield D r) (mem_marked.mpr (Or.inl ⟨r, hr, rfl⟩)) f ?_))
      rwa [yield_other fun d hd he => hk ⟨d, hd, he⟩]
  · -- an aggregate's facts
    rw [aggs a ha] at hfd
    exact (hkeep fun d hd he => nohead a.stand (stand_lv ha) d hd (he.trans (Agg.derive_head hfd))).mpr
      (hM.aggs a ha f hfd)
  · -- each fact is founded
    have down : ∀ g, Founded (marked S D) [] (P.map (mark D)) N g → (∀ d ∈ D, d.mark ≠ g.1) → Founded S D P M g := by
      intro g hg
      induction hg with
      | entered h =>
        intro hno
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        by_cases hk : ∃ d ∈ D, g.1 = d.ft
        · obtain ⟨d, hd, hk⟩ := hk
          rw [mark_dflt hf hd hk] at hno
          exact absurd rfl (hno d hd)
        · rw [mark_other fun d hd hk' => hk ⟨d, hd, hk'⟩]
          exact .entered hg
      | @rule r' g Q hr _ hQN hn hgd _ ih =>
        intro hno
        rcases mem_marked.mp hr with ⟨r, hrS, rfl⟩ | ⟨d, hd, rfl⟩
        · -- a rule of the schema, over what the premises hold but D's names
          have hread : ∀ l ∈ r.legs, ∀ v, (l.ft, v) ∈ Q ↔ (l.ft, v) ∈ Q.filter fun f => !isMark D f.1 :=
              fun l hl v => by
            have : isMark D l.ft = false := by
              rw [← Bool.not_eq_true, isMark_iff]
              rintro ⟨d, hd, he⟩
              exact nofree r (rule_lv hrS) l hl d hd he
            simp [List.mem_filter, this]
          have hgr : g ∈ Join.derive Q r ∧ ¬ Holds D P g := by
            by_cases hk : ∃ d ∈ D, r.head = d.ft
            · obtain ⟨d, hd, hk⟩ := hk
              obtain ⟨h1, h2⟩ := (mem_derive_yield (find_dflt hf hd hk) fun w hw =>
                long hrS hd hk w (hQN _ hw)).mp hgd
              refine ⟨h1, ?_⟩
              rintro ⟨d', hd', he, K, hK, x, hx, hxk, ha⟩
              obtain rfl := hf.once d' hd' d hd (he.trans ((derive_shape h1).1.trans hk))
              have hx' : (d'.mark, x.2) ∈ N := (hmarks hd').mpr (by rw [← hxk]; exact hx)
              have hl : holdLeg d' r K ∈ (yield D r).legs := by
                simp only [yield, find_dflt hf hd' hk]
                exact List.mem_append_right _ (List.mem_map_of_mem hK)
              have := h2 K hK x.2 (hn _ hl rfl _ hx')
              rw [ha] at this
              cases this
            · rw [yield_other fun d hd he => hk ⟨d, hd, he⟩] at hgd
              refine ⟨hgd, ?_⟩
              rintro ⟨d, hd, he, -⟩
              exact hk ⟨d, hd, ((derive_shape hgd).1.symm.trans he.symm)⟩
          refine .rule (Q.filter fun f => !isMark D f.1) hrS (fun q hq => ?_) (fun q hq => ?_)
            (fun l hl hneg v hv => ?_)
            ((Join.derive_on hread).1 g hgr.1) hgr.2
          · obtain ⟨hq, hm⟩ := List.mem_filter.mp hq
            exact ih q hq fun d hd he => by simp [isMark_iff.mpr ⟨d, hd, he⟩] at hm
          · obtain ⟨hq, hm⟩ := List.mem_filter.mp hq
            exact (hkeep fun d hd he => by simp [isMark_iff.mpr ⟨d, hd, he⟩] at hm).mpr (hQN q hq)
          · exact (hread l hl v).mp (hn l (yield_legs hl) hneg v ((hkeep (nofree r (rule_lv hrS) l hl)).mp hv))
        · -- what is entered stands
          obtain ⟨h1, h2, -⟩ := mem_derive_stand.mp hgd
          have := (hmarks hd).mp (hQN _ h2)
          rw [← h1] at this
          exact .entered this
      | @agg a g ha hgd =>
        intro _
        exact .agg ha ((aggs a ha).symm ▸ hgd)
    have hno : ∀ d ∈ D, d.mark ≠ f.1 := fun d hd he => by
      have := hfree f h
      simp [isMark_iff.mpr ⟨d, hd, he⟩] at this
    exact down f (hM.least f ((hkeep hno).mp h)) hno

end

/-- What the schema's rules derive over M. -/
def given (S : CSchema) (M : List Fact) : List Fact := S.rules.flatMap (Join.derive M)

theorem mem_given {S : CSchema} {M : List Fact} {f : Fact} : f ∈ given S M ↔ ∃ r ∈ S.rules, f ∈ Join.derive M r :=
  List.mem_flatMap

/-- Whether f is its fact type's default over M: the rules give it, and no other value at any of its keys. -/
def isDefault (S : CSchema) (D : List Dflt) (M : List Fact) (f : Fact) : Bool :=
  D.any fun d => d.ft == f.1 && decide (f ∈ given S M) &&
    (given S M).all fun g => !(g.1 == f.1) || decide (g = f) || d.keys.all fun K => !agreeB K g.2 f.2

theorem isDefault_iff {S : CSchema} {D : List Dflt} {M : List Fact} {f : Fact} : isDefault S D M f = true ↔
    ∃ d ∈ D, d.ft = f.1 ∧ f ∈ given S M ∧
      ∀ g ∈ given S M, g.1 = f.1 → g ≠ f → ∀ K ∈ d.keys, agreeB K g.2 f.2 = false := by
  simp only [isDefault, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, and_assoc]
  refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun g => forall_congr' fun _ => ?_
  constructor
  · rintro ((h | h) | h) h1 h2
    · exact absurd h1 h
    · exact absurd h h2
    · exact h
  · intro h
    by_cases h1 : g.1 = f.1
    · by_cases h2 : g = f
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (h h1 h2)
    · exact Or.inl (Or.inl h1)

/-- What was entered, read back: the facts of M of the input fact types I, less each that is its fact type's default. -/
def readBack (S : CSchema) (D : List Dflt) (I : List String) (M : List Fact) : List Fact :=
  M.filter fun f => I.contains f.1 && !isDefault S D M f

theorem mem_readBack {S : CSchema} {D : List Dflt} {I : List String} {M : List Fact} {f : Fact} :
    f ∈ readBack S D I M ↔ f ∈ M ∧ f.1 ∈ I ∧ isDefault S D M f = false := by
  simp [readBack, List.mem_filter]

/-- The facts of a fact type with a default agree at no key of it. -/
def KeysHold (D : List Dflt) (M : List Fact) : Prop :=
  ∀ d ∈ D, ∀ K ∈ d.keys, ∀ f ∈ M, ∀ g ∈ M, f.1 = d.ft → g.1 = d.ft → agreeB K f.2 g.2 = true → f = g

/-- No default depends on itself: a rule of a fact type with a default reads only fact types that rank below it. -/
def ReadsBelow (S : CSchema) (D : List Dflt) (ρ : String → Nat) : Prop :=
  ∀ r ∈ S.rules, ∀ d ∈ D, r.head = d.ft → ∀ l ∈ r.legs, ρ l.ft < ρ r.head

/-- A rule derives what it does from the facts of the fact types it reads. -/
theorem derive_reads {Q : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.derive Q r) :
    f ∈ Join.derive (Q.filter fun q => r.legs.any (·.ft == q.1)) r :=
  (Join.derive_on fun l hl v => by
    have : (r.legs.any fun l' => l'.ft == l.ft) = true := List.any_eq_true.mpr ⟨l, hl, by simp⟩
    simp [List.mem_filter, this]).1 f h

/-- Over a model whose facts keep the keys of the fact types with a default, none of whose defaults depends on itself:
the model stands over what is read back from it, as it does over what was entered. -/
theorem readBack_stands {S : CSchema} {D : List Dflt} {I : List String} {P M : List Fact} {ρ : String → Nat}
    (hO : ∀ d ∈ D, ∀ d' ∈ D, d.ft = d'.ft → d = d') (hρ : Ranked S ρ) (hb : ReadsBelow S D ρ) (hk : KeysHold D M)
    (hP : ∀ f ∈ P, f.1 ∈ I) (hM : Stands S D P M) :
    Stands S D (readBack S D I M) M := by
  -- an entered fact that agrees with a fact of the model at a key is that fact
  have held : ∀ f ∈ M, Holds D (readBack S D I M) f → f ∈ readBack S D I M := by
    rintro f hf ⟨d, hd, he, K, hK, g, hg, hgd, ha⟩
    rw [← hk d hd K hK g (mem_readBack.mp hg).1 f hf hgd he.symm ha]
    exact hg
  refine ⟨fun f h => (mem_readBack.mp h).1, fun r hr f hf => ?_, hM.aggs, ?_⟩
  · -- what was entered in a rule's value's place is read back: the rules give that place another value
    rcases hM.rules r hr f hf with h | ⟨d, hd, he, K, hK, g, hg, hgd, ha⟩
    · exact Or.inl h
    · by_cases hfM : f ∈ M
      · exact Or.inl hfM
      · refine Or.inr ⟨d, hd, he, K, hK, g, mem_readBack.mpr ⟨hM.base g hg, hP g hg, ?_⟩, hgd, ha⟩
        rw [← Bool.not_eq_true, isDefault_iff]
        rintro ⟨d', hd', he', -, hno⟩
        obtain rfl := hO d' hd' d hd (he'.trans hgd)
        have := hno f (mem_given.mpr ⟨r, hr, hf⟩) (he.symm.trans hgd.symm) (fun h => hfM (h ▸ hM.base g hg)) K hK
        rw [agreeB_symm ha] at this
        cases this
  · -- each fact is entered as read back, or derived from facts that rank no higher
    have main : ∀ k, ∀ f ∈ M, ρ f.1 ≤ k → Founded S D (readBack S D I M) M f := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        intro f hfM hrk
        have hs := hM.least f hfM
        induction hs with
        | @entered f h =>
          by_cases hm : f ∈ readBack S D I M
          · exact .entered hm
          · -- an entered fact not read back is its fact type's default, given by a rule from facts of lower ranks
            have hdf : isDefault S D M f = true := by
              rw [← Bool.not_eq_false]
              exact fun hn => hm (mem_readBack.mpr ⟨hfM, hP f h, hn⟩)
            obtain ⟨d, hd, he, hg, -⟩ := isDefault_iff.mp hdf
            obtain ⟨r, hr, hfd⟩ := mem_given.mp hg
            obtain ⟨hh, -⟩ := derive_shape hfd
            refine .rule (M.filter fun q => r.legs.any (·.ft == q.1)) hr (fun q hq => ?_)
              (fun q hq => (List.mem_filter.mp hq).1) (fun l hl _ v hv => ?_) (derive_reads hfd)
              fun h => hm (held f hfM h)
            · obtain ⟨hqM, hql⟩ := List.mem_filter.mp hq
              obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hql
              have := hb r hr d hd (hh.symm.trans he.symm) l hl
              rw [beq_iff_eq.mp hle, ← hh] at this
              exact ih _ (Nat.lt_of_lt_of_le this hrk) q hqM (Nat.le_refl _)
            · exact List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨l, hl, by simp⟩⟩
        | @rule r f Q hr _ hQM hn hfd _ ihQ =>
          by_cases hm : f ∈ readBack S D I M
          · exact .entered hm
          · obtain ⟨hh, -⟩ := derive_shape hfd
            refine .rule (Q.filter fun q => r.legs.any (·.ft == q.1)) hr (fun q hq => ?_)
              (fun q hq => hQM q (List.mem_filter.mp hq).1) (fun l hl hneg v hv => ?_) (derive_reads hfd)
              fun h => hm (held f hfM h)
            · obtain ⟨hqQ, hql⟩ := List.mem_filter.mp hq
              obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hql
              have := hρ.le r hr l hl
              rw [beq_iff_eq.mp hle, ← hh] at this
              exact ihQ q hqQ (hQM q hqQ) (Nat.le_trans this hrk)
            · exact List.mem_filter.mpr ⟨hn l hl hneg v hv, List.any_eq_true.mpr ⟨l, hl, by simp⟩⟩
        | agg ha hfd => exact .agg ha hfd
    exact fun f hf => main _ f hf (Nat.le_refl _)

/-- What is read back from the model is what gives it: closing it reaches the model again. -/
theorem readBack_model {S : CSchema} {D : List Dflt} {I : List String} {P : List Fact} {ρ : String → Nat}
    (hst : Stratified S.lv) (hms : Stratified (marked S D).lv) (hs : ∀ a ∈ S.aggs, a.Sym) (hf : Fresh S D)
    (hE : Entries D P) (hρ : Ranked S ρ) (hb : ReadsBelow S D ρ) (hk : KeysHold D (defaultModel S D P))
    (hP : ∀ f ∈ P, f.1 ∈ I) (hR : Entries D (readBack S D I (defaultModel S D P))) :
    Same (defaultModel S D (readBack S D I (defaultModel S D P))) (defaultModel S D P) :=
  stands_unique hst hs (defaultModel_stands hf hR hms)
    (readBack_stands hf.once hρ hb hk hP (defaultModel_stands hf hE hms))

/-- The rules the marked schema's levels are read off: each of the schema's, reading what it reads and names of D's
besides, and the rules by which what is entered stands. -/
theorem mem_marked_lv {S : CSchema} {D : List Dflt} {r' : Join.JRule} (h : r' ∈ (marked S D).lv) :
    (∃ r ∈ S.lv, r'.head = r.head ∧ ∀ l ∈ r'.legs, l ∈ r.legs ∨ ∃ d ∈ D, l.ft = d.mark) ∨
      ∃ d ∈ D, standRule d = r' := by
  rcases List.mem_append.mp h with h | h
  · rcases mem_marked.mp h with ⟨r, hr, rfl⟩ | h
    · refine Or.inl ⟨r, rule_lv hr, yield_head D r, fun l hl => ?_⟩
      simp only [yield] at hl
      split at hl
      · rename_i d hd
        rcases List.mem_append.mp hl with hl | hl
        · exact Or.inl hl
        · obtain ⟨K, -, rfl⟩ := List.mem_map.mp hl
          exact Or.inr ⟨d, List.mem_of_find?_eq_some hd, rfl⟩
      · exact Or.inl hl
    · exact Or.inr h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨a.stand, stand_lv ha, rfl, fun l hl => Or.inl hl⟩

section
variable {S : CSchema} {D : List Dflt}

/-- No rule of the marked schema derives a name of D's. -/
theorem marked_head (hf : Fresh S D) {r' : Join.JRule} (h : r' ∈ (marked S D).lv) {d : Dflt} (hd : d ∈ D) :
    r'.head ≠ d.mark := by
  rcases mem_marked_lv h with ⟨r, hr, he, -⟩ | ⟨d', hd', rfl⟩
  · rw [he]; exact (hf.free d hd r hr).1
  · exact fun he => hf.other d hd d' hd' he.symm

/-- An edge of the marked schema's graph that ends at no name of D's is one of the schema's. -/
theorem marked_edge {a b : String} (h : (a, b) ∈ depEdges (marked S D).lv) (hb : ∀ d ∈ D, b ≠ d.mark) :
    (a, b) ∈ depEdges S.lv := by
  obtain ⟨r', hr', l, hl, rfl, rfl⟩ := mem_depEdges.mp h
  rcases mem_marked_lv hr' with ⟨r, hr, he, hlegs⟩ | ⟨d, hd, rfl⟩
  · rcases hlegs l hl with hl | ⟨d, hd, he'⟩
    · exact mem_depEdges.mpr ⟨r, hr, l, hl, he.symm, rfl⟩
    · exact absurd he' (hb d hd)
  · simp only [standRule, List.mem_singleton] at hl
    exact absurd (by rw [hl]) (hb d hd)

/-- A path of the marked schema's graph that ends at no name of D's is one of the schema's. -/
theorem marked_path (hf : Fresh S D) {a b : String} (h : Path (depEdges (marked S D).lv) a b)
    (hb : ∀ d ∈ D, b ≠ d.mark) : Path (depEdges S.lv) a b := by
  induction h with
  | edge h => exact .edge (marked_edge h hb)
  | step _ h ih =>
    refine .step (ih fun d hd he => ?_) (marked_edge h hb)
    obtain ⟨r', hr', -, -, he', -⟩ := mem_depEdges.mp h
    exact marked_head hf hr' hd (he'.trans he)

/-- The marked schema is stratified where the schema is: its names are derived by no rule. -/
theorem stratified_marked (hf : Fresh S D) (hs : Stratified S.lv) : Stratified (marked S D).lv := by
  have hc := (stratifiedB_iff _ _ _ (depEdges_closed S.lv)).mp (stratB_sound S.lv ((stratB_iff _).mpr hs))
  refine stratified_of _ fun e he => ?_
  obtain ⟨r', hr', l, hl, hn, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges (marked S D).lv from he)
  rcases mem_marked_lv hr' with ⟨r, hr, hh, hlegs⟩ | ⟨d, hd, rfl⟩
  · have hno : ∀ d ∈ D, e.1 ≠ d.mark := fun d hd h => marked_head hf hr' hd (h1.trans h)
    rcases hlegs l hl with hl | ⟨d, hd, hld⟩
    · obtain ⟨hne, hnp⟩ := hc (e.1, e.2) (mem_negEdges.mpr ⟨r, hr, l, hl, hn, hh.symm.trans h1, h2⟩)
      exact ⟨hne, fun hp => hnp (marked_path hf hp hno)⟩
    · refine ⟨fun h => hno d hd (h.trans (h2.symm.trans hld)), fun hp => ?_⟩
      obtain ⟨c, hc⟩ := path_start hp
      obtain ⟨r'', hr'', -, -, he', -⟩ := mem_depEdges.mp hc
      exact marked_head hf hr'' hd (he'.trans (h2.symm.trans hld))
  · simp only [standRule, List.mem_singleton] at hl
    rw [hl] at hn
    cases hn

/-- The model with defaults holds no fact under a name of D's, and each of a fact type with a default a value for each
role. -/
theorem defaultModel_entries {P : List Fact} (hf : Fresh S D) (hP : Entries D P) (hs : Stratified S.lv) :
    Entries D (defaultModel S D P) := fun f h d hd => by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have := (List.mem_filter.mp h).2
    rw [Bool.not_eq_true', ← Bool.not_eq_true, isMark_iff] at this
    exact this ⟨d, hd, he.symm⟩
  · cases (defaultModel_stands hf hP (stratified_marked hf hs)).least f h with
    | entered h => exact (hP f h d hd).2 he
    | rule _ hr _ _ _ hfd _ =>
      obtain ⟨hh, hl⟩ := derive_shape hfd
      rw [hl, hf.arity d hd _ hr (hh.symm.trans he)]
    | agg ha hfd => exact absurd ((Agg.derive_head hfd).symm.trans he) (hf.rules d hd _ ha)

end

/-- **What was entered is read back.** Where no default depends on itself and the model keeps the keys of the fact types
with a default, closing what is read back from the model reaches the model. -/
theorem readBack_exact {S : CSchema} {D : List Dflt} {I : List String} {P : List Fact} {ρ : String → Nat}
    (hs : Stratified S.lv) (ha : ∀ a ∈ S.aggs, a.Sym) (hf : Fresh S D) (hE : Entries D P) (hρ : Ranked S ρ)
    (hb : ReadsBelow S D ρ) (hk : KeysHold D (defaultModel S D P)) (hP : ∀ f ∈ P, f.1 ∈ I) :
    Same (defaultModel S D (readBack S D I (defaultModel S D P))) (defaultModel S D P) :=
  readBack_model hs (stratified_marked hf hs) ha hf hE hρ hb hk hP fun f h =>
    defaultModel_entries hf hE hs f (mem_readBack.mp h).1

end Core
