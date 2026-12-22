import LambdaHost.Core.ReachCheck

/-! # The loop that fills the tags

From the changed facts, each round takes the values new since the last one, passes them on, and reads the store for the
facts that hold them. It ends when no value is new. What it has then is all the plan says of the change (Closed) and
every fact the plan reads (Read), and it has asked for each value of each tag once. -/
namespace Core.Reach

/-- A value of a tag. -/
abbrev Filled := Tag × String

/-- What an emit says of a fact. -/
def Emit.fill (e : Emit) (f : Fact) : Option Filled :=
  if e.consts.all fun c => f.2[c.1]? == some c.2 then some (e.tag, valueAt? f e.pos) else none

theorem Emit.fills_of {e : Emit} {f : Fact} {T : Values} (h : ∀ x, e.fill f = some x → T x.1 x.2) : e.Fills T f := by
  intro hc
  refine h (e.tag, valueAt? f e.pos) ?_
  rw [Emit.fill, ite_eq_left]
  exact List.all_eq_true.mpr fun ⟨i, c⟩ hm => beq_iff_eq.mpr (hc i c hm)

/-- The store's answers: the facts of a type with one of these values at a role, and all of a type. -/
structure Store where
  role : String → Nat → List String → List Fact
  whole : String → List Fact

/-- Every fact asked for is answered, and only facts the store holds are. -/
structure Store.Answers (s : Store) (O : Fact → Prop) : Prop where
  role : ∀ k j xs f, O f → f.1 = k → valueAt? f (some j) ∈ xs → f ∈ s.role k j xs
  whole : ∀ k f, O f → f.1 = k → f ∈ s.whole k
  held : ∀ k j xs, ∀ f ∈ s.role k j xs, O f ∧ f.1 = k ∧ valueAt? f (some j) ∈ xs
  heldWhole : ∀ k, ∀ f ∈ s.whole k, O f ∧ f.1 = k

/-- What a node reads for these values. -/
def Store.ask (s : Store) (n : Node) (xs : List String) : List Fact :=
  match n.pos with
  | some j => s.role n.ft j xs
  | none => s.whole n.ft

/-- The reads a tag's values call for: those by a role, then those of a whole fact type. -/
def Plan.readsOf (p : Plan) (t : Tag) : List (Node × List Emit) :=
  p.reads.filter (fun r => r.1.src == t && r.1.pos.isSome) ++ p.reads.filter (fun r => r.1.src == t && r.1.pos.isNone)

theorem mem_readsOf {p : Plan} {t : Tag} {r : Node × List Emit} : r ∈ p.readsOf t ↔ r ∈ p.reads ∧ r.1.src = t := by
  simp only [Plan.readsOf, List.mem_append, List.mem_filter, Bool.and_eq_true, beq_iff_eq, ← and_or_left]
  cases r.1.pos <;> simp

/-- What the values of one tag say: the tags filled, and the facts read. -/
def stepSpec (p : Plan) (s : Store) (t : Tag) (xs : List String) : List Filled × List Fact :=
  let got := (p.readsOf t).map fun r => (r.2, s.ask r.1 xs)
  (((p.flows.filter (·.1 == t)).flatMap fun f => xs.map (f.2, ·)) ++ (p.gives.filter (·.1 == t)).map (·.2) ++
      got.flatMap fun (es, fs) => es.flatMap fun e => fs.filterMap e.fill,
    got.flatMap (·.2))

/-- The loop's state: the values not yet followed, those followed, and the facts read. -/
structure State where
  new : List Filled
  done : List Filled
  read : List Fact

/-- The tags among these values, each once with its values. -/
def groupsOf (xs : List Filled) : List (Tag × List String) :=
  (ddS (xs.map (·.1))).map fun t => (t, (xs.filter (·.1 == t)).map (·.2))

theorem mem_groupsOf {xs : List Filled} {t : Tag} {x : String} (h : (t, x) ∈ xs) :
    ∃ vs, (t, vs) ∈ groupsOf xs ∧ x ∈ vs :=
  ⟨_, List.mem_map.mpr ⟨t, mem_ddS.mpr (List.mem_map_of_mem h), rfl⟩,
    List.mem_map.mpr ⟨(t, x), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩⟩

theorem groupsOf_sub {xs : List Filled} {t : Tag} {vs : List String} (h : (t, vs) ∈ groupsOf xs) :
    ∀ x ∈ vs, (t, x) ∈ xs := by
  obtain ⟨t', _, he⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  intro x hx
  obtain ⟨⟨t'', x'⟩, hf, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hf
  obtain rfl : t'' = t' := by simpa using ht
  exact hm

def roundSpec (p : Plan) (s : Store) (st : State) : State :=
  let answers := (groupsOf st.new).map fun g => stepSpec p s g.1 g.2
  { new := (ddS (answers.flatMap (·.1))).filter fun x => !decide (x ∈ st.done ++ st.new)
    done := st.done ++ st.new
    read := st.read ++ answers.flatMap (·.2) }

/-- Rounds while a value is new, at most k of them. -/
def rounds (p : Plan) (s : Store) : Nat → State → State
  | 0, st => st
  | k + 1, st => if st.new.isEmpty then st else rounds p s k (roundSpec p s st)

/-- What the changed facts fill. -/
def startSpec (p : Plan) (E : List Fact) : State :=
  { new := ddS (E.flatMap fun f => ((p.seeds.filter (·.1 == f.1)).flatMap (·.2)).filterMap (·.fill f))
    done := [], read := [] }

/-! ## What it finds -/

private def Has (st : State) : Values := fun t x => (t, x) ∈ st.done ∨ (t, x) ∈ st.new
private def Done (st : State) : Values := fun t x => (t, x) ∈ st.done

/-- What the values followed say is had, and the facts they read are read. -/
private structure Followed (p : Plan) (O E : Fact → Prop) (st : State) : Prop where
  seeds : ∀ f, E f → ∀ es, (f.1, es) ∈ p.seeds → ∀ e ∈ es, e.Fills (Has st) f
  reads : ∀ n es, (n, es) ∈ p.reads → ∀ f, O f → n.Reads (Done st) f → f ∈ st.read ∧ ∀ e ∈ es, e.Fills (Has st) f
  flows : ∀ s t, (s, t) ∈ p.flows → ∀ x, Done st s x → Has st t x
  gives : ∀ s t c, (s, t, c) ∈ p.gives → ∀ x, Done st s x → Has st t c
  only : ∀ f ∈ st.read, Read p (Done st) O f

private theorem fills_mono {e : Emit} {f : Fact} {T T' : Values} (h : ∀ t x, T t x → T' t x) (hf : e.Fills T f) :
    e.Fills T' f := fun hc => h _ _ (hf hc)

private theorem reads_mono {n : Node} {f : Fact} {T T' : Values} (h : ∀ t x, T t x → T' t x) (hf : n.Reads T f) :
    n.Reads T' f := ⟨hf.1, hf.2.imp fun _ hx => ⟨h _ _ hx.1, hx.2⟩⟩

private theorem has_round {p : Plan} {s : Store} {st : State} {t : Tag} {x : String}
    (h : (t, x) ∈ st.done ++ st.new ∨ ∃ g ∈ groupsOf st.new, (t, x) ∈ (stepSpec p s g.1 g.2).1) :
    Has (roundSpec p s st) t x := by
  by_cases hd : (t, x) ∈ st.done ++ st.new
  · exact .inl hd
  · obtain ⟨g, hg, hx⟩ := h.resolve_left hd
    refine .inr (List.mem_filter.mpr ⟨mem_ddS.mpr (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, hx⟩), ?_⟩)
    simpa using hd

private theorem followed_round {p : Plan} {s : Store} {O E : Fact → Prop} (answers : s.Answers O) {st : State}
    (h : Followed p O E st) : Followed p O E (roundSpec p s st) := by
  have keep : ∀ t x, Has st t x → Has (roundSpec p s st) t x := fun t x hx =>
    has_round (.inl (List.mem_append.mpr hx))
  have old : ∀ t x, Done st t x → Done (roundSpec p s st) t x := fun _ _ hx => List.mem_append_left _ hx
  have split : ∀ t x, Done (roundSpec p s st) t x → Done st t x ∨ ∃ vs, (t, vs) ∈ groupsOf st.new ∧ x ∈ vs :=
    fun _ _ hx => (List.mem_append.mp hx).imp_right mem_groupsOf
  -- a node read for one of the values followed this round has its facts
  have asked : ∀ {n es f x vs}, (n, es) ∈ p.reads → O f → f.1 = n.ft → (n.src, vs) ∈ groupsOf st.new → x ∈ vs →
      (∀ j, n.pos = some j → valueAt? f (some j) = x) → f ∈ s.ask n vs := by
    intro n es f x vs _ ho hk _ hx hv
    unfold Store.ask
    cases hp : n.pos with
    | none => exact answers.whole _ _ ho hk
    | some j => exact answers.role _ _ _ _ ho hk (hv j hp ▸ hx)
  have here : ∀ {n es vs}, (n, es) ∈ p.reads → (n.src, vs) ∈ groupsOf st.new →
      (es, s.ask n vs) ∈ (p.readsOf n.src).map fun r => (r.2, s.ask r.1 vs) := fun hn _ =>
    List.mem_map.mpr ⟨_, mem_readsOf.mpr ⟨hn, rfl⟩, rfl⟩
  refine ⟨fun f hf es hs e he => fills_mono keep (h.seeds f hf es hs e he), ?_, ?_, ?_, ?_⟩
  · rintro n es hn f ho ⟨hk, x, hx, hv⟩
    rcases split _ _ hx with hx | ⟨vs, hg, hx⟩
    · obtain ⟨hr, hs⟩ := h.reads n es hn f ho ⟨hk, x, hx, hv⟩
      exact ⟨List.mem_append_left _ hr, fun e he => fills_mono keep (hs e he)⟩
    · have hf := asked hn ho hk hg hx hv
      have hh := here hn hg
      refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_, hg, rfl⟩,
        List.mem_flatMap.mpr ⟨_, hh, hf⟩⟩), fun e he => Emit.fills_of fun y hy => has_round (.inr ⟨_, hg, ?_⟩)⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hh, List.mem_flatMap.mpr ⟨e, he, ?_⟩⟩)
      exact List.mem_filterMap.mpr ⟨f, hf, hy⟩
  · intro a b hf x hx
    rcases split _ _ hx with hx | ⟨vs, hg, hx⟩
    · exact keep _ _ (h.flows a b hf x hx)
    · refine has_round (.inr ⟨_, hg, List.mem_append_left _ (List.mem_append_left _ ?_)⟩)
      exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hf, by simp⟩, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · intro a b c hf x hx
    rcases split _ _ hx with hx | ⟨vs, hg, _⟩
    · exact keep _ _ (h.gives a b c hf x hx)
    · refine has_round (.inr ⟨_, hg, List.mem_append_left _ (List.mem_append_right _ ?_)⟩)
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hf, by simp⟩, rfl⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨ho, n, es, hn, hr⟩ := h.only f hf
      exact ⟨ho, n, es, hn, reads_mono old hr⟩
    · obtain ⟨_, ha, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨⟨t, vs⟩, hg, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, ha, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨⟨n, es⟩, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hn, rfl⟩ := mem_readsOf.mp hm
      have done : ∀ x ∈ vs, Done (roundSpec p s st) n.src x := fun x hx =>
        List.mem_append_right _ (groupsOf_sub hg x hx)
      simp only [Store.ask] at hf
      cases hp : n.pos with
      | none =>
        rw [hp] at hf
        obtain ⟨ho, hk⟩ := answers.heldWhole _ f hf
        obtain ⟨_, hd, he⟩ := List.mem_map.mp hg
        obtain ⟨⟨t, x⟩, hx, rfl⟩ := List.mem_map.mp (mem_ddS.mp hd)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨ho, n, es, hn, hk, x, List.mem_append_right _ hx, fun j hj => by rw [hp] at hj; cases hj⟩
      | some j =>
        rw [hp] at hf
        obtain ⟨ho, hk, hx⟩ := answers.held _ _ _ f hf
        exact ⟨ho, n, es, hn, hk, _, done _ hx, fun i hi => by rw [hp] at hi; cases hi; rfl⟩

private theorem followed_rounds {p : Plan} {s : Store} {O E : Fact → Prop} (answers : s.Answers O) :
    ∀ k st, Followed p O E st → Followed p O E (rounds p s k st)
  | 0, _, h => h
  | k + 1, st, h => by
    rw [rounds]
    split
    · exact h
    · exact followed_rounds answers k _ (followed_round answers h)

private theorem followed_start (p : Plan) (O : Fact → Prop) (E : List Fact) :
    Followed p O (· ∈ E) (startSpec p E) := by
  refine ⟨fun f hf es hs e he => Emit.fills_of fun x hx => .inr (mem_ddS.mpr ?_), ?_, ?_, ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨e, List.mem_flatMap.mpr ⟨(f.1, es), ?_, he⟩, hx⟩⟩
    exact List.mem_filter.mpr ⟨hs, by simp⟩
  · rintro n _ _ f _ ⟨_, x, hx, _⟩
    cases hx
  · rintro _ _ _ _ ⟨⟩
  · rintro _ _ _ _ _ ⟨⟩
  · rintro _ ⟨⟩

/-- **What the loop finds is all the plan says.** Once no value is new, the tags hold what the plan says of the
changed facts and of every fact read, and the facts read are exactly those the plan reads. -/
theorem loop_closed {p : Plan} {s : Store} {O : Fact → Prop} (answers : s.Answers O) (E : List Fact) (k : Nat)
    (still : (rounds p s k (startSpec p E)).new = []) :
    let st := rounds p s k (startSpec p E)
    Closed p (fun t x => (t, x) ∈ st.done) O (· ∈ E) ∧
      ∀ f, f ∈ st.read ↔ Read p (fun t x => (t, x) ∈ st.done) O f := by
  intro st
  have h := followed_rounds answers k _ (followed_start p O E)
  have same : ∀ t x, Has st t x → (t, x) ∈ st.done := fun t x hx => hx.resolve_right (by rw [still]; exact List.not_mem_nil)
  exact ⟨⟨fun f hf es hs e he => fills_mono same (h.seeds f hf es hs e he),
      fun n es hn f ho hr e he => fills_mono same ((h.reads n es hn f ho hr).2 e he),
      fun a b hf x hx => same _ _ (h.flows a b hf x hx), fun a b c hf x hx => same _ _ (h.gives a b c hf x hx)⟩,
    fun f => ⟨h.only f, fun ⟨ho, n, es, hn, hr⟩ => (h.reads n es hn f ho hr).1⟩⟩

/-! ## What it costs -/

/-- The statements a round asks: one for each read of each tag with a new value, whatever the number of values. -/
def askedIn (p : Plan) (st : State) : Nat :=
  ((groupsOf st.new).map fun g => (p.readsOf g.1).length).sum

/-- The statements at most k rounds ask. -/
def askedFor (p : Plan) (s : Store) : Nat → State → Nat
  | 0, _ => 0
  | k + 1, st => if st.new.isEmpty then 0 else askedIn p st + askedFor p s k (roundSpec p s st)

private theorem sum_reads (rs : List (Node × List Emit)) : ∀ ts : List Tag, ts.Nodup →
    (ts.map fun t => (rs.filter (·.1.src == t)).length).sum ≤ rs.length
  | [], _ => by simp
  | t :: ts, h => by
    obtain ⟨hn, h⟩ := List.nodup_cons.mp h
    have rest := sum_reads (rs.filter fun r => !(r.1.src == t)) ts h
    have same : ∀ t' ∈ ts, ((rs.filter fun r => !(r.1.src == t)).filter (·.1.src == t')).length =
        (rs.filter (·.1.src == t')).length := by
      intro t' ht'
      rw [List.filter_filter]
      congr 1
      refine List.filter_congr fun r _ => ?_
      by_cases h' : r.1.src = t'
      · have : t' ≠ t := fun e => hn (e ▸ ht')
        simp [h', this]
      · simp [h']
    rw [List.map_congr_left same] at rest
    have parts : (rs.filter (·.1.src == t)).length + (rs.filter fun r => !(r.1.src == t)).length = rs.length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
        List.length_eq_countP_add_countP (fun r : Node × List Emit => r.1.src == t)]
      congr 1
    simp only [List.map_cons, List.sum_cons]
    omega

theorem nodup_ddS' {α : Type} [DecidableEq α] : ∀ xs : List α, (ddS xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [ddS]
    split
    · exact nodup_ddS' xs
    · exact List.nodup_cons.mpr ⟨fun h => ‹x ∉ xs› (mem_ddS.mp h), nodup_ddS' xs⟩

/-- A round asks at most one statement for each read of the plan. -/
theorem askedIn_le (p : Plan) (st : State) : askedIn p st ≤ p.reads.length := by
  have := sum_reads p.reads (ddS (st.new.map (·.1))) (nodup_ddS' _)
  have parts : ∀ t, (p.readsOf t).length = (p.reads.filter (·.1.src == t)).length := by
    intro t
    simp only [Plan.readsOf]
    induction p.reads with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.length_append] at ih
      simp only [List.filter_cons, List.length_append]
      cases h : r.1.src == t <;> cases hp : r.1.pos <;> simp <;> omega
  simpa [askedIn, groupsOf, List.map_map, Function.comp_def, parts] using this

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
    xs.length ≤ ys.length
  | [], _, _, _ => by simp
  | x :: xs, ys, h, sub => by
    obtain ⟨hn, h⟩ := List.nodup_cons.mp h
    have hx := sub x List.mem_cons_self
    have := nodup_length_le xs (ys.erase x) h fun y hy =>
      (List.mem_erase_of_ne fun e : y = x => hn (e ▸ hy)).mpr (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem once_round {p : Plan} {s : Store} {st : State} (once : (st.done ++ st.new).Nodup) :
    ((roundSpec p s st).done ++ (roundSpec p s st).new).Nodup :=
  List.nodup_append.mpr ⟨once, (nodup_ddS' _).filter _, fun a ha b hb e => by
    have := (List.mem_filter.mp hb).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this (e ▸ ha)⟩

private theorem among_round {p : Plan} {s : Store} {U : List Filled}
    (within : ∀ t vs, (∀ x ∈ vs, (t, x) ∈ U) → ∀ x ∈ (stepSpec p s t vs).1, x ∈ U) {st : State}
    (among : ∀ x ∈ st.done ++ st.new, x ∈ U) :
    ∀ x ∈ (roundSpec p s st).done ++ (roundSpec p s st).new, x ∈ U := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact among x hx
  · obtain ⟨_, ha, hx⟩ := List.mem_flatMap.mp (mem_ddS.mp (List.mem_filter.mp hx).1)
    obtain ⟨⟨t, vs⟩, hg, rfl⟩ := List.mem_map.mp ha
    exact within t vs (fun y hy => among _ (List.mem_append_right _ (groupsOf_sub hg y hy))) x hx

/-- Each value followed is followed once, and is one of U. -/
theorem rounds_once {p : Plan} {s : Store} {U : List Filled}
    (within : ∀ t vs, (∀ x ∈ vs, (t, x) ∈ U) → ∀ x ∈ (stepSpec p s t vs).1, x ∈ U) :
    ∀ k (st : State), (st.done ++ st.new).Nodup → (∀ x ∈ st.done ++ st.new, x ∈ U) →
      (rounds p s k st).done.Nodup ∧ ∀ x ∈ (rounds p s k st).done, x ∈ U
  | 0, _, once, all => ⟨(List.nodup_append.mp once).1, fun x hx => all x (List.mem_append_left _ hx)⟩
  | k + 1, st, once, all => by
    rw [rounds]
    split
    · exact ⟨(List.nodup_append.mp once).1, fun x hx => all x (List.mem_append_left _ hx)⟩
    · exact rounds_once within k _ (once_round once) (among_round within all)

/-- **The loop ends, and its cost is bounded.** Where every value a round can fill is one of U, the loop ends within
as many rounds as U has values, one for each at the most, and asks at most the plan's reads in each round. -/
theorem loop_ends {p : Plan} {s : Store} {U : List Filled}
    (within : ∀ t vs, (∀ x ∈ vs, (t, x) ∈ U) → ∀ x ∈ (stepSpec p s t vs).1, x ∈ U) :
    ∀ k (st : State), st.done.length + k = U.length + 1 → (st.done ++ st.new).Nodup →
      (∀ x ∈ st.done ++ st.new, x ∈ U) →
      (rounds p s k st).new = [] ∧ askedFor p s k st ≤ k * p.reads.length ∧
        askedFor p s k st + st.done.length * p.reads.length ≤ (rounds p s k st).done.length * p.reads.length
  | 0, st, hk, once, among => by
    have := nodup_length_le _ _ once among
    simp only [List.length_append] at this
    omega
  | k + 1, st, hk, once, among => by
    rw [rounds, askedFor]
    split
    · rename_i he
      exact ⟨List.isEmpty_iff.mp he, by simp, by simp⟩
    · rename_i he
      have pos : 0 < st.new.length := List.length_pos_iff.mpr fun h => he (by simp [h])
      have once' := once_round (p := p) (s := s) once
      have among' := among_round (s := s) within among
      have more : (roundSpec p s st).done.length = st.done.length + st.new.length := List.length_append
      -- a round that fills several values takes the place of the rounds it saves
      obtain ⟨m, hm⟩ : ∃ m, k = m + (st.new.length - 1) := by
        have := nodup_length_le _ _ once among
        simp only [List.length_append] at this
        exact ⟨k - (st.new.length - 1), by omega⟩
      have few := loop_ends within m (roundSpec p s st) (by omega) once' among'
      have enough : ∀ j n (st : State), (rounds p s n st).new = [] →
          rounds p s (n + j) st = rounds p s n st ∧ askedFor p s (n + j) st = askedFor p s n st := by
        intro j n
        induction n with
        | zero =>
          intro st h
          cases j with
          | zero => exact ⟨rfl, rfl⟩
          | succ j => simp only [rounds] at h; simp [rounds, askedFor, h]
        | succ n ih =>
          intro st h
          rw [Nat.add_right_comm]
          simp only [rounds, askedFor] at h ⊢
          split
          · exact ⟨rfl, rfl⟩
          · rename_i hn
            simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨h1, h2⟩ := ih _ h
            exact ⟨h1, by rw [h2]⟩
      obtain ⟨e1, e2⟩ := enough (st.new.length - 1) m _ few.1
      rw [hm, e1, e2]
      have one := askedIn_le p st
      refine ⟨few.1, ?_, ?_⟩
      · have : m * p.reads.length ≤ (m + (st.new.length - 1)) * p.reads.length := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul]
        omega
      · have h := few.2.2
        rw [more, Nat.add_mul] at h
        have : 1 * p.reads.length ≤ st.new.length * p.reads.length := Nat.mul_le_mul_right _ pos
        omega

end Core.Reach
