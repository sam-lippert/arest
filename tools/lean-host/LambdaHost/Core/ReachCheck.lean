import LambdaHost.Core.ReachCorrect

/-! # The plan of what a change reaches, checked

The plan is checked against the schema once, when it is made, and a schema whose plan fails is not compiled. The check
follows each rule as the plan does: from each leg a changed fact can match, and from the conclusion. What it finds to
hold is what the model over the loaded facts needs (model_asked): every rule carries what covers a fact it sees to its
conclusion, and every stored fact seen in giving a conclusion asked for is read. -/
namespace Core.Reach
open Join

/-! ## What the tags hold -/

abbrev Values := Tag → String → Prop

def valueAt? (f : Fact) (pos : Option Nat) : String := (pos.bind (f.2[·]?)).getD ""

/-- A fact fills a tag with its value at the position, where it holds the values stated. -/
def Emit.Fills (e : Emit) (T : Values) (f : Fact) : Prop :=
  (∀ i c, (i, c) ∈ e.consts → f.2[i]? = some c) → T e.tag (valueAt? f e.pos)

/-- A fact a node reads: of its fact type, with one of the tag's values at the role, or any where it is read whole. -/
def Node.Reads (n : Node) (T : Values) (f : Fact) : Prop :=
  f.1 = n.ft ∧ ∃ x, T n.src x ∧ ∀ j, n.pos = some j → valueAt? f (some j) = x

/-- The tags hold all the plan says: what each changed fact and each fact read fills, and what is passed on. -/
structure Closed (p : Plan) (T : Values) (O E : Fact → Prop) : Prop where
  seeds : ∀ f, E f → ∀ es, (f.1, es) ∈ p.seeds → ∀ e ∈ es, e.Fills T f
  reads : ∀ n es, (n, es) ∈ p.reads → ∀ f, O f → n.Reads T f → ∀ e ∈ es, e.Fills T f
  flows : ∀ s t, (s, t) ∈ p.flows → ∀ x, T s x → T t x
  gives : ∀ s t c, (s, t, c) ∈ p.gives → ∀ x, T s x → T t c

/-- A fact whose values are where a changed one's would be. -/
def Covered (p : Plan) (T : Values) (f : Fact) : Prop :=
  f.1 ∈ p.changes ∧ ∀ es, (f.1, es) ∈ p.seeds → ∀ e ∈ es, e.Fills T f

/-- A conclusion or a constraint's key asked for. -/
def Wanted (p : Plan) (T : Values) (f : Fact) : Prop :=
  ∃ key t, (p.keys ++ p.checks).lookup f.1 = some (key, t) ∧ T t (valueAt? f key)

/-- A stored fact the plan reads. -/
def Read (p : Plan) (T : Values) (O : Fact → Prop) (f : Fact) : Prop :=
  O f ∧ ∃ n es, (n, es) ∈ p.reads ∧ n.Reads T f

/-! ## Looked up by hash -/

theorem mem_gather {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] {x : α} {k : κ} : ∀ {l : List (κ × List α)},
    x ∈ (gather l).getD k [] ↔ ∃ xs, (k, xs) ∈ l ∧ x ∈ xs
  | [] => by simp [gather]
  | (k', xs) :: l => by
    have ih := mem_gather (x := x) (k := k) (l := l)
    simp only [gather, List.foldr_cons, Std.HashMap.getD_insert] at ih ⊢
    split
    · rename_i h
      obtain rfl := eq_of_beq h
      simp only [List.mem_append, ih, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (h | ⟨ys, h, hx⟩)
        · exact ⟨xs, .inl rfl, h⟩
        · exact ⟨ys, .inr h, hx⟩
      · rintro ⟨ys, rfl | h, hx⟩
        · exact .inl hx
        · exact .inr ⟨ys, h, hx⟩
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨ys, h, hx⟩; exact ⟨ys, List.mem_cons_of_mem _ h, hx⟩
      · rintro ⟨ys, h', hx⟩
        rcases List.mem_cons.mp h' with e | h'
        · exact absurd (by simp [(Prod.mk.inj e).1]) h
        · exact ⟨ys, h', hx⟩

theorem firsts_get {α : Type} {k : String} : ∀ {l : List (String × α)}, (firsts l)[k]? = l.lookup k
  | [] => by simp [firsts]
  | (k', v) :: l => by
    have ih := firsts_get (k := k) (l := l)
    simp only [firsts, List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons] at ih ⊢
    by_cases h : k' = k
    · subst h; simp
    · have h1 : (k' == k) = false := by simp [h]
      have h2 : (k == k') = false := by simp [Ne.symm h]
      simp [h1, h2, ih]

/-! ## The check -/

structure Index where
  views : Std.HashMap String (List Emit)
  reads : Std.HashMap Node (List Emit)
  read : Std.HashSet Node
  flows : Std.HashSet (Tag × Tag)
  gives : Std.HashSet (Tag × Tag × String)
  given : Std.HashMap (Tag × String) (List Tag)
  keys : Std.HashMap String (Option Nat × Tag)
  changes : Std.HashSet String

def Plan.index (p : Plan) : Index :=
  { views := gather p.seeds, reads := gather p.reads, read := .ofList (p.reads.map (·.1)), flows := .ofList p.flows
    gives := .ofList p.gives, given := gather (p.gives.map fun (a, t, c) => ((a, c), [t])), keys := firsts (p.keys ++ p.checks), changes := .ofList p.changes }

abbrev Known := List (Nat × List Tag)

/-- The tag that holds the value at a position of each fact holding these values. -/
def tagOf (es : List Emit) (cs : Consts) (j : Nat) : Option Tag :=
  (es.find? fun e => e.pos == some j && e.consts == cs).map (·.tag)

/-- The tags for a variable at a role of a leg read by nodes: one for each node, and the one of the changed facts. No
tag holds the values of a literal relation. -/
def learn (I : Index) (literal : String → Bool) (ft : String) (cs : Consts) (nodes : List Node) (j : Nat) :
    Option (List Tag) := do
  guard (!literal ft)
  let read ← nodes.mapM fun n => tagOf (I.reads.getD n []) cs j
  if I.changes.contains ft then return (← tagOf (I.views.getD ft []) cs j) :: read else return read

/-- The tags a leg is read by: those of its variable at the role, one that holds the value it states there, or, for a leg
read whole, one that holds a value wherever the join is asked. A fact type with no table is not read. -/
def sources (I : Index) (e : Schema) (legs : Array Leg) (active : List Tag) (known : Known) (l : Leg)
    (i : Nat) (pos : Option Nat) : Option (List Tag) :=
  if !e.tables.contains l.ft then some [] else match pos with
    | none => (active.find? fun t => I.read.contains ⟨l.ft, none, t⟩).map ([·])
    | some j => match l.args[j]? with
      | some (.val c) => (active.findSome? fun a =>
          (I.given.getD (a, c) []).find? fun t => I.read.contains ⟨l.ft, some j, t⟩).map ([·])
      | _ => ((shared legs i).find? (·.2 == j)).bind fun v => known.lookup v.1

/-- Follow a join's legs in an order. -/
def walkLegs (I : Index) (e : Schema) (legs : Array Leg) (active : List Tag) :
    List (Nat × Option Nat) → Known → Option Known
  | [], known => some known
  | (i, pos) :: rest, known => do
    let l ← legs[i]?
    let srcs ← sources I e legs active known l i pos
    let nodes : List Node := srcs.map (⟨l.ft, pos, ·⟩)
    guard (nodes.all I.read.contains)
    let more := if l.neg then [] else (varsOf l).filterMap fun (v, j) =>
      (learn I e.literal.contains l.ft (constsOf l) nodes j).map (v, ·)
    walkLegs I e legs active rest (known ++ more)

/-- Whether a conclusion's values are where each of its views has them. -/
def concludes (I : Index) (active : List Tag) (known : Known) (out : List Arg) (e : Emit) : Bool :=
  (e.consts.any fun (i, c) => match out[i]? with | some (.val c') => c != c' | _ => false) ||
    match e.pos.bind (out[·]?) with
    | some (.var v) => ((known.lookup v).map fun ts => ts.all fun t => t == e.tag || I.flows.contains (t, e.tag)).getD false
    | some (.val c) => active.any fun a => I.gives.contains (a, e.tag, c)
    | none => e.pos.isNone && active.any fun a => I.gives.contains (a, e.tag, "")

/-- From a leg a changed fact can match. -/
def spreads (I : Index) (e : Schema) (r : JRule) (legs : Array Leg) (i : Nat) : Bool :=
  match legs[i]? with
  | none => true
  | some l => !I.changes.contains l.ft ||
    let vs := I.views.getD l.ft []
    let cs := constsOf l
    let known := (shared legs i).filterMap fun (v, j) => (tagOf vs cs j).map fun t => (v, [t])
    let active := (vs.filter fun x => x.consts.all cs.contains).map (·.tag)
    let rest := (List.range legs.size).erase i
    I.changes.contains r.head &&
      match walkLegs I e legs active (order e legs rest.length rest (known.map (·.1))) known with
      | none => false
      | some known => (I.views.getD r.head []).all (concludes I active known r.out)

/-- From the value a conclusion is asked for at its key. -/
def supported (I : Index) (e : Schema) (r : JRule) (legs : Array Leg) : Bool :=
  match I.keys[r.head]? with
  | none => false
  | some (key, t) =>
    let known : Known := match key.bind (r.out[·]?) with | some (.var v) => [(v, [t])] | _ => []
    let ord := order e legs legs.size (List.range legs.size) (known.map (·.1))
    (walkLegs I e legs [t] ord known).isSome && (List.range legs.size).all fun i => ord.any (·.1 == i)

/-- Every conclusion's key is a view of it, and each fact stored of a fact type that can change is read. -/
def ownRows (I : Index) (e : Schema) (k : String) : Bool :=
  !e.tables.contains k || (I.views.getD k []).any fun x => x.consts.isEmpty && I.read.contains ⟨k, x.pos, x.tag⟩

def keyed (I : Index) (e : Schema) (k : String) (key : Option Nat) (t : Tag) : Bool :=
  (I.views.getD k []).contains ⟨[], key, t⟩ && (!e.tables.contains k || I.read.contains ⟨k, key, t⟩)

/-- The facts alike a changed one under a uniqueness constraint are read, by a role it spans or whole. -/
def alike (I : Index) (e : Schema) (k : String) (span : List Nat) : Bool :=
  !e.tables.contains k || !I.changes.contains k || (I.views.getD k []).any fun x =>
    x.consts.isEmpty && x.pos.all span.contains && I.read.contains ⟨k, x.pos, x.tag⟩

/-- The plan checked: every rule and every constraint's join, the facts themselves, the keys, and the uniqueness
constraints; `within` names the roles a constraint's rows are compared by, to which its key belongs. -/
def Plan.ok (p : Plan) (e : Schema) (rules : List JRule) (ucs : List (String × List Nat) := [])
    (within : List (String × List Nat) := []) : Bool :=
  let I := p.index
  (rules.all fun r =>
    let legs := r.legs.toArray
    supported I e r legs && (List.range legs.size).all (spreads I e r legs)) &&
  p.changes.all (ownRows I e) && ((p.keys ++ p.checks).all fun (k, key, t) => keyed I e k key t) &&
  (ucs.all fun (k, span) => alike I e k span) &&
  within.all fun (h, among) => (I.keys[h]?).all fun (key, _) => key.all among.contains

/-! ## What the check shows -/

theorem mem_view {p : Plan} {k : String} {e : Emit} :
    e ∈ p.index.views.getD k [] ↔ ∃ es, (k, es) ∈ p.seeds ∧ e ∈ es := mem_gather

theorem mem_read {p : Plan} {n : Node} {e : Emit} :
    e ∈ p.index.reads.getD n [] ↔ ∃ es, (n, es) ∈ p.reads ∧ e ∈ es := mem_gather

theorem read_node {p : Plan} {n : Node} : p.index.read.contains n = true ↔ ∃ es, (n, es) ∈ p.reads := by
  simp [Plan.index, Std.HashSet.contains_ofList]

theorem changes_iff {p : Plan} {k : String} : p.index.changes.contains k = true ↔ k ∈ p.changes := by
  simp [Plan.index, Std.HashSet.contains_ofList]

private theorem tagOf_some {es : List Emit} {cs : Consts} {j : Nat} {t : Tag} (h : tagOf es cs j = some t) :
    ∃ e ∈ es, e.pos = some j ∧ e.consts = cs ∧ e.tag = t := by
  simp only [tagOf, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨e, List.mem_of_find?_eq_some he, hp.1, hp.2, rfl⟩

private theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some ys =>
        simp [ha, hl] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, List.mem_cons_self, ha⟩
        · obtain ⟨z, hz, he⟩ := mapM_mem hl x hx
          exact ⟨z, List.mem_cons_of_mem _ hz, he⟩

theorem mem_varsOf {l : Leg} {v j : Nat} (h : (v, j) ∈ varsOf l) : l.args[j]? = some (.var v) := by
  simp only [varsOf, List.mem_filterMap] at h
  obtain ⟨⟨a, i⟩, hm, h⟩ := h
  cases a with
  | val c => simp at h
  | var w =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [List.mem_zipIdx_iff_getElem?] using hm

theorem mem_constsOf {l : Leg} {j : Nat} {c : String} (h : (j, c) ∈ constsOf l) : l.args[j]? = some (.val c) := by
  simp only [constsOf, List.mem_filterMap] at h
  obtain ⟨⟨a, i⟩, hm, h⟩ := h
  cases a with
  | var w => simp at h
  | val d =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [List.mem_zipIdx_iff_getElem?] using hm

private theorem saidVars_take {legs : List Leg} {i : Nat} {v : Nat}
    (h : (((legs.take i).filter (!·.neg)).flatMap fun m => (varsOf m).map (·.1)).contains v = true) :
    v ∈ saidVars (legs.take i) := by
  simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_filter, Bool.not_eq_true', List.mem_map] at h
  obtain ⟨m, ⟨hm, hn⟩, ⟨w, j⟩, hj, rfl⟩ := h
  exact mem_saidVars.mpr ⟨m, hm, hn, mem_vars.mpr (List.mem_of_getElem? (mem_varsOf hj))⟩

/-- A variable a leg shares at a role has there the value the assignment gives it. -/
theorem sees_shared {legs : List Leg} {i v j : Nat} {l : Leg} {σ : Nat → String} {g : Fact}
    (hl : legs[i]? = some l) (h : (v, j) ∈ shared legs.toArray i) (seen : Sees (legs.take i) σ l g) :
    g.2[j]? = some (σ v) := by
  simp only [shared, List.getElem?_toArray, hl] at h
  cases hn : l.neg with
  | true =>
    simp only [hn, ite_true, List.mem_filter] at h
    exact seen.var j v (mem_varsOf h.1) (saidVars_take (by simpa using h.2))
  | false =>
    simp only [hn, Bool.false_eq_true, ite_false] at h
    rw [seen.row hn, List.getElem?_map, mem_varsOf h]
    rfl

private theorem valueAt_of {g : Fact} {j : Nat} {x : String} (h : g.2[j]? = some x) : valueAt? g (some j) = x := by
  simp [valueAt?, h]

private theorem consts_seen {before : List Leg} {l : Leg} {σ : Nat → String} {g : Fact} (seen : Sees before σ l g) :
    ∀ i c, (i, c) ∈ constsOf l → g.2[i]? = some c := fun i c h => seen.val i c (mem_constsOf h)

/-- The tags known for a variable hold its value. -/
def Knows (T : Values) (σ : Nat → String) (known : Known) : Prop :=
  ∀ v ts, known.lookup v = some ts → ∃ t ∈ ts, T t (σ v)

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} : ∀ {l : List (α × β)},
    l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      obtain rfl := eq_of_beq hk
      simp only [Option.some.injEq] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

variable {p : Plan} {T : Values} {A O E : Fact → Prop} {e : Schema}

/-- The facts a join may see: stored ones, each of a fact type with a table, covered ones, and the literal ones. -/
structure Within (p : Plan) (T : Values) (e : Schema) (A O : Fact → Prop) : Prop where
  stored : ∀ f, O f → e.tables.contains f.1 = true
  all : ∀ f, A f → O f ∨ Covered p T f ∨ e.literal.contains f.1 = true

private theorem walk_sound (closed : Closed p T O E) (within : Within p T e A O) {legs : List Leg} {σ : Nat → String} (live : Live σ legs A)
    {active : List Tag} (on : ∀ a ∈ active, ∃ x, T a x) :
    ∀ (ord : List (Nat × Option Nat)) (known known' : Known),
      walkLegs p.index e legs.toArray active ord known = some known' → Knows T σ known →
      Knows T σ known' ∧ ∀ i pos, (i, pos) ∈ ord → ∀ l, legs[i]? = some l → ∀ g, Sees (legs.take i) σ l g →
        O g → Read p T O g
  | [], known, known', h, hk => by
    simp only [walkLegs, Option.some.injEq] at h
    exact ⟨h ▸ hk, fun _ _ h => by simp at h⟩
  | (i, pos) :: rest, known, known', h, hk => by
    simp only [walkLegs, List.getElem?_toArray, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, srcs, hs, _, hg, h⟩ := h
    have hread : ∀ s ∈ srcs, ∃ es, ((⟨l.ft, pos, s⟩ : Node), es) ∈ p.reads := by
      have : (srcs.map fun s => (⟨l.ft, pos, s⟩ : Node)).all p.index.read.contains = true := by
        cases ha : (srcs.map fun s => (⟨l.ft, pos, s⟩ : Node)).all p.index.read.contains with
        | true => rfl
        | false => simp [guard, ha] at hg
      simp only [List.all_map, List.all_eq_true, Function.comp_apply] at this
      exact fun s hs => read_node.mp (this s hs)
    -- a stored fact the leg sees is read by one of the nodes
    have here : ∀ g, Sees (legs.take i) σ l g → O g → ∃ s ∈ srcs, Node.Reads ⟨l.ft, pos, s⟩ T g := by
      intro g seen ho
      have ht : e.tables.contains l.ft = true := seen.ft ▸ within.stored g ho
      simp only [sources, ht, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      cases pos with
      | none =>
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, ha, rfl⟩ := hs
        obtain ⟨x, hx⟩ := on a (List.mem_of_find?_eq_some ha)
        exact ⟨a, List.mem_singleton_self _, seen.ft, x, hx, fun _ h => by cases h⟩
      | some j =>
        dsimp only at hs
        split at hs
        · rename_i c hc
          simp only [Option.map_eq_some_iff, List.findSome?_eq_some_iff] at hs
          obtain ⟨s, ⟨_, a, _, rfl, hs, _⟩, rfl⟩ := hs
          obtain ⟨ts, hg, hm⟩ := mem_gather.mp (List.mem_of_find?_eq_some hs)
          simp only [List.mem_map, Prod.mk.injEq] at hg
          obtain ⟨⟨a', t, c'⟩, hg, ⟨rfl, rfl⟩, rfl⟩ := hg
          obtain rfl := List.mem_singleton.mp hm
          obtain ⟨x, hx⟩ := on a' (by simp)
          refine ⟨_, List.mem_singleton_self _, seen.ft, c', closed.gives a' _ c' hg x hx, fun k hk => ?_⟩
          obtain rfl := Option.some.inj hk
          exact valueAt_of (seen.val _ _ hc)
        simp only [Option.bind_eq_some_iff] at hs
        obtain ⟨⟨v, j'⟩, hf, hs⟩ := hs
        have hj := List.find?_some hf
        obtain rfl : j' = j := by simpa using hj
        obtain ⟨s, hm, ht⟩ := hk v srcs hs
        refine ⟨s, hm, seen.ft, σ v, ht, fun k hk => ?_⟩
        obtain rfl := Option.some.inj hk
        exact valueAt_of (sees_shared hl (List.mem_of_find?_eq_some hf) seen)
    have read : ∀ g, Sees (legs.take i) σ l g → O g → Read p T O g := by
      intro g seen ho
      obtain ⟨s, hs, hr⟩ := here g seen ho
      obtain ⟨es, he⟩ := hread s hs
      exact ⟨ho, _, es, he, hr⟩
    have learnt : Knows T σ (known ++ if l.neg then [] else (varsOf l).filterMap fun (v, j) =>
        (learn p.index e.literal.contains l.ft (constsOf l) (srcs.map (⟨l.ft, pos, ·⟩)) j).map (v, ·)) := by
      intro v ts h
      rw [List.lookup_append, Option.or_eq_some_iff] at h
      rcases h with h | ⟨_, h⟩
      · exact hk v ts h
      cases hn : l.neg with
      | true => simp [hn] at h
      | false =>
        have h := lookup_mem h
        simp only [hn, Bool.false_eq_true, ite_false, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨w, j⟩, hw, us, hu, rfl, rfl⟩ := h
        have seen := sees_rowOf (legs.take i) σ hn
        have at' : valueAt? (rowOf σ l) (some j) = σ w :=
          valueAt_of (by simp [rowOf, mem_varsOf hw, ev])
        have fills : ∀ e : Emit, e.pos = some j → e.consts = constsOf l → e.Fills T (rowOf σ l) → T e.tag (σ w) := by
          intro e hp hc hf
          have := hf (hc ▸ consts_seen seen)
          rwa [hp, at'] at this
        simp only [learn, Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_map] at hu
        obtain ⟨_, hlit, got, hgot, hu⟩ := hu
        have hlit : ¬e.literal.contains l.ft = true := by
          intro h
          simp [guard, h] at hlit
        rcases within.all _ (live l (List.mem_of_getElem? hl) hn) with ho | hc | hc
        · obtain ⟨s, hs, hr⟩ := here _ seen ho
          obtain ⟨t, ht, htag⟩ := mapM_mem hgot s hs
          obtain ⟨e, he, hp, hc, rfl⟩ := tagOf_some htag
          obtain ⟨es, hes, he⟩ := mem_read.mp he
          refine ⟨e.tag, ?_, fills e hp hc (closed.reads _ es hes _ ho hr e he)⟩
          split at hu
          · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hu
            obtain ⟨t', _, hu⟩ := hu
            simp only [Option.pure_def, Option.some.injEq] at hu
            exact hu ▸ List.mem_cons_of_mem _ ht
          · simp only [Option.pure_def, Option.some.injEq] at hu
            exact hu ▸ ht
        · have hch : p.index.changes.contains l.ft = true := changes_iff.mpr hc.1
          rw [ite_eq_left hch] at hu
          simp only [Option.bind_eq_some_iff] at hu
          obtain ⟨t, ht, hu⟩ := hu
          simp only [Option.pure_def, Option.some.injEq] at hu
          obtain ⟨e, he, hp, hcs, rfl⟩ := tagOf_some ht
          obtain ⟨es, hes, he⟩ := mem_view.mp he
          exact ⟨e.tag, hu ▸ List.mem_cons_self, fills e hp hcs (hc.2 es hes e he)⟩
        · exact absurd hc hlit
    obtain ⟨h1, h2⟩ := walk_sound closed within live on rest _ known' h learnt
    refine ⟨h1, fun k pos' hm l' hl' g seen ho => ?_⟩
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain rfl := Option.some.inj (hl.symm.trans hl')
      exact read g seen ho
    · exact h2 k pos' hm l' hl' g seen ho

private theorem concludes_sound (closed : Closed p T O E) {r : JRule} {σ : Nat → String} {known : Known}
    (hk : Knows T σ known) {active : List Tag} (on : ∀ a ∈ active, ∃ x, T a x) {e : Emit}
    (h : concludes p.index active known r.out e = true) : e.Fills T (says r σ) := by
  intro agrees
  simp only [concludes, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.any_eq_true] at h
    obtain ⟨⟨i, c⟩, hm, h⟩ := h
    have := agrees i c hm
    simp only [says, List.getElem?_map] at this
    cases ho : r.out[i]? with
    | none => simp [ho] at h
    | some a =>
      cases a with
      | var v => simp [ho] at h
      | val d =>
        simp only [ho, Option.map_some, ev, Option.some.injEq] at this
        simp [ho, this] at h
  · split at h
    · rename_i v ho
      obtain ⟨j, hj, hv⟩ := Option.bind_eq_some_iff.mp ho
      cases hl : known.lookup v with
      | none => simp [hl] at h
      | some ts =>
        obtain ⟨t, ht, hT⟩ := hk v ts hl
        simp only [hl, Option.map_some, Option.getD_some, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        have value : valueAt? (says r σ) e.pos = σ v := by
          rw [hj]; exact valueAt_of (by simp [says, hv, ev])
        rw [value]
        rcases h t ht with rfl | hf
        · exact hT
        · exact closed.flows t e.tag (by simpa [Plan.index, Std.HashSet.contains_ofList] using hf) _ hT
    · rename_i c ho
      obtain ⟨j, hj, hv⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨a, ha, hg⟩ := List.any_eq_true.mp h
      obtain ⟨x, hx⟩ := on a ha
      have value : valueAt? (says r σ) e.pos = c := by
        rw [hj]; exact valueAt_of (by simp [says, hv, ev])
      rw [value]
      exact closed.gives a e.tag c (by simpa [Plan.index, Std.HashSet.contains_ofList] using hg) x hx
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨a, ha, hg⟩ := List.any_eq_true.mp h.2
      obtain ⟨x, hx⟩ := on a ha
      have value : valueAt? (says r σ) e.pos = "" := by simp [h.1, valueAt?]
      rw [value]
      exact closed.gives a e.tag "" (by simpa [Plan.index, Std.HashSet.contains_ofList] using hg) x hx

private theorem at_split {legs before post : List Leg} {l : Leg} (h : legs = before ++ l :: post) :
    legs[before.length]? = some l ∧ legs.take before.length = before ∧ before.length < legs.length := by
  subst h
  simp

/-- A rule the check accepts carries what covers a fact it sees to its conclusion. -/
theorem spreads_sound (closed : Closed p T O E) (within : Within p T e A O) {r : JRule}
    (h : ∀ i < r.legs.length, spreads p.index e r r.legs.toArray i = true) :
    Spreads A (Covered p T) r.legs fun σ => Covered p T (says r σ) := by
  intro σ live before l post eq g seen _ hc
  obtain ⟨hl, htake, hlt⟩ := at_split eq
  have h := h _ hlt
  rw [← htake] at seen
  simp only [spreads, List.getElem?_toArray, hl, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hch : p.index.changes.contains l.ft = true := changes_iff.mpr (seen.ft ▸ hc.1)
  rw [hch] at h
  simp only [Bool.true_eq_false, false_or, Bool.and_eq_true] at h
  obtain ⟨hhead, h⟩ := h
  have view : ∀ x ∈ p.index.views.getD l.ft [], x.Fills T g := by
    intro x hx
    obtain ⟨es, hes, hx⟩ := mem_view.mp hx
    exact hc.2 es (seen.ft ▸ hes) x hx
  have start : Knows T σ ((shared r.legs.toArray before.length).filterMap fun (v, j) =>
      (tagOf (p.index.views.getD l.ft []) (constsOf l) j).map fun t => (v, [t])) := by
    intro v ts hv
    have hv := lookup_mem hv
    simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hv
    obtain ⟨⟨w, j⟩, hw, t, ht, rfl, rfl⟩ := hv
    obtain ⟨x, hx, hp, hcs, rfl⟩ := tagOf_some ht
    refine ⟨x.tag, List.mem_singleton_self _, ?_⟩
    have := view x hx (hcs ▸ consts_seen seen)
    rwa [hp, valueAt_of (sees_shared hl hw seen)] at this
  have on : ∀ a ∈ ((p.index.views.getD l.ft []).filter fun x => x.consts.all (constsOf l).contains).map (·.tag),
      ∃ x, T a x := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hx, hcs⟩ := List.mem_filter.mp hx
    refine ⟨_, view x hx fun i c hi => consts_seen seen i c ?_⟩
    simpa using List.all_eq_true.mp hcs _ hi
  split at h
  · simp at h
  · rename_i known hw
    have := walk_sound closed within live on _ _ _ hw start
    refine ⟨changes_iff.mp hhead, fun es hes x hx => ?_⟩
    exact concludes_sound closed this.1 on (List.all_eq_true.mp h x (mem_view.mpr ⟨es, hes, hx⟩))

/-- Every stored fact a rule the check accepts sees in giving a conclusion asked for is read. -/
theorem supported_sound (closed : Closed p T O E) (within : Within p T e A O) {r : JRule} (h : supported p.index e r r.legs.toArray = true) :
    Supported A O (Read p T O) r.legs fun σ => Wanted p T (says r σ) := by
  intro σ live wanted before l post eq g seen ho
  obtain ⟨hl, htake, hlt⟩ := at_split eq
  rw [← htake] at seen
  obtain ⟨key, t, hkey, hT⟩ := wanted
  have : p.index.keys[r.head]? = some (key, t) := by simpa [Plan.index, firsts_get, says] using hkey
  simp only [supported, this, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hw, hall⟩ := h
  obtain ⟨known, hw⟩ := Option.isSome_iff_exists.mp hw
  have start : Knows T σ (match key.bind (r.out[·]?) with | some (.var v) => [(v, [t])] | _ => []) := by
    intro v ts hv
    split at hv
    · rename_i w hw
      obtain ⟨j, hj, ho⟩ := Option.bind_eq_some_iff.mp hw
      have hv := lookup_mem hv
      simp only [List.mem_singleton, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨t, List.mem_singleton_self _, ?_⟩
      rwa [hj, valueAt_of (g := says r σ) (x := σ v) (by simp [says, ho, ev])] at hT
    · simp at hv
  have done := walk_sound closed within live (active := [t]) (fun a ha => by
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_, hT⟩) _ _ _ hw start
  have := hall before.length (by simpa using hlt)
  obtain ⟨⟨i, pos⟩, hm, hi⟩ := List.any_eq_true.mp this
  obtain rfl : i = before.length := by simpa using hi
  exact done.2 _ pos hm l hl g seen ho

/-- What the check finds wrong, in words. -/
def Plan.faults (p : Plan) (e : Schema) (rules : List JRule) (ucs within : List (String × List Nat)) : List String :=
  let I := p.index
  (rules.flatMap fun r =>
    let legs := r.legs.toArray
    let name := s!"{r.head} over {r.legs.map fun l => (if l.neg then "not " else "") ++ l.ft}"
    (if supported I e r legs then [] else [name ++ ": not all that supports it is read"]) ++
      ((List.range legs.size).filter fun i => !spreads I e r legs i).map fun i =>
        name ++ s!": a change to leg {i + 1} does not reach it") ++
  ((p.changes.filter fun k => !ownRows I e k).map (s!"{·}: its own facts are not read")) ++
  (((p.keys ++ p.checks).filter fun (k, key, t) => !keyed I e k key t).map fun (k, _) => s!"{k}: its key has no view") ++
  ((ucs.filter fun (k, span) => !alike I e k span).map fun (k, span) =>
    s!"{k}: the facts alike under the uniqueness constraint over {span} are not read") ++
  (within.filter fun (h, among) => (I.keys[h]?).any fun (key, _) => key.any (!among.contains ·)).map fun (h, _) =>
    s!"{h}: it is asked for by a role it does not compare"

end Core.Reach
