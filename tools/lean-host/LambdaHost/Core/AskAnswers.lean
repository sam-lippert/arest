import LambdaHost.Core.AskForms
/-
A QUERY EVALUATED. evalF evaluates a query over a table of its fact types' rows, each node's sources first, by the form
its first member names among those held, and answers what Query.rows says (evalF_run).
-/
namespace Core.Ask
open Mu Algebra Reach

/-- What a table keyed by name answers of a fact type: its rows. -/
def At (ix : Obj) (k : String) (rs : List Row) : Prop :=
  evF (.prim "theta:has_key") (.q [.a k, ix]) = some (tv true) ∧
    ∃ more, evF (.prim "theta:at_key") (.q [.a k, ix]) = some (.q (.q [.a k, rowsO rs] :: more))

/-- A table of names finds no sequence. -/
def Named (ix : Obj) : Prop := ∀ xs, evF (.prim "theta:has_key") (.q [.q xs, ix]) = some (tv false)

/-! ## The form of a node -/

def choose : List (String × Form) → Form
  | [] => .sel 0
  | (s, f) :: l => .cond (isF s) f (choose l)

/-- The forms held, by name. -/
def ops : List (String × Form) :=
  [("sel", .comp (withValF (.prim "eq")) twoArgs), ("starts", .comp (withValF startsP) twoArgs),
    ("contains", .comp (withValF containsP) twoArgs), ("cmp", .comp (withColF (Compare.holdsF .lt)) twoArgs),
    ("startscol", .comp (withColF startsP) twoArgs), ("containscol", .comp (withColF containsP) twoArgs),
    ("proj", .comp projF oneArg), ("pairwith", .comp pairwithF oneArg), ("flat", .comp flatF src1),
    ("join", projAtF 4 (.comp (.prim "dedup") (.comp joinF (.pair src1 src2)))),
    ("joinon", projAtF 5 (.comp (.prim "dedup") (.comp joinonF (.pair (argF 4) (.pair src1 src2))))),
    ("minus", .comp minusF (.pair src1 src2)), ("union", .comp unionF (.pair src1 src2)), ("count", .comp countF oneArg),
    ("sum", .comp (foldF Agg.sumF) twoArgs), ("avg", .comp (foldF Agg.avgF) twoArgs), ("min", .comp (foldF Compare.minF) twoArgs),
    ("max", .comp (foldF Compare.maxF) twoArgs)]

theorem opF_eq : opF = choose ops := rfl

theorem evF_isF (s h : String) (as : List Obj) (y : Obj) :
    evF (isF s) (.q [.q (.a h :: as), y]) = some (tv (h == s)) := by
  show prim "eq" (.q [.a h, .a s]) = _
  rw [prim_eq]
  rfl

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

theorem choose_run {h : String} {as : List Obj} {y v : Obj} {f : Form} :
    ∀ l : List (String × Form), l.lookup h = some f → Ans defs reg f (.q [.q (.a h :: as), y]) v →
      Ans defs reg (choose l) (.q [.q (.a h :: as), y]) v
  | [], hl, _ => by cases hl
  | (s, g) :: l, hl, hf => by
    rw [List.lookup] at hl
    refine Ans.when hd (b := h == s) rfl (evF_isF s h as y) (fun e => ?_) fun e => ?_
    · rw [e] at hl; cases hl; exact hf
    · rw [e] at hl; exact choose_run l hl hf

/-- A node's own form, among the forms held. -/
theorem opF_run {h : String} {as : List Obj} {y v : Obj} {f : Form} (hl : ops.lookup h = some f)
    (hf : Ans defs reg f (.q [.q (.a h :: as), y]) v) : Ans defs reg opF (.q [.q (.a h :: as), y]) v := by
  rw [opF_eq]
  exact choose_run hd ops hl hf

/-! ## A node over its sources -/

theorem name_run {ix : Obj} {k : String} {rs : List Row} (h : At ix k rs) (d : Nat) :
    Ans defs reg (evalF d) (.q [.a k, ix]) (rowsO rs) := by
  obtain ⟨h1, more, h2⟩ := h
  have hr : Ans defs reg rowsF (.q [.a k, ix]) (rowsO rs) := .pure hd rfl (by
    rw [rowsF, evF_comp, evF_comp, evF_comp, evF_pair, sel1, sel2]
    simp only [Option.bind_some]
    rw [h2]; rfl)
  have ht : evF isNameF (.q [.a k, ix]) = some (tv true) := h1
  cases d with
  | zero => exact .when hd rfl ht (fun _ => hr) fun e => by cases e
  | succ d => exact .when hd rfl ht (fun _ => hr) fun e => by cases e

/-- A node that is no name: its form over its sources' rows. -/
theorem node_run {ix v : Obj} (hx : Named ix) {d : Nat} {as : List Obj} {srcs : List (Obj × List Row)}
    (hs : evF srcsF (.q as) = some (.q (srcs.map (·.1))))
    (h : ∀ s ∈ srcs, Ans defs reg (evalF d) (.q [s.1, ix]) (rowsO s.2))
    (ho : Ans defs reg opF (.q [.q as, .q (srcs.map fun s => rowsO s.2)]) v) :
    Ans defs reg (evalF (d + 1)) (.q [.q as, ix]) v := by
  refine .when hd rfl (show evF isNameF (.q [.q as, ix]) = some (tv false) from hx as) (fun e => by cases e) fun _ => ?_
  refine .comp hd (.pair hd (.pure hd rfl rfl) (.comp hd (.pure (v := .q (srcs.map fun s => .q [s.1, ix])) hd rfl ?_)
    (.each hd h))) ho
  rw [evF_comp, evF_pair, evF_comp, sel1, sel2]
  simp only [Option.bind_some]
  rw [hs]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, List.map_map]
  rfl

theorem projAt_none {k : Nat} {f : Form} {as : List Obj} {y v : Obj} (hk : as.length = k - 1)
    (hf : Ans defs reg f (.q [.q as, y]) v) : Ans defs reg (projAtF k f) (.q [.q as, y]) v := by
  refine .when hd rfl (b := true) ?_ (fun _ => hf) fun e => by cases e
  rw [evF_comp, evF_pair, evF_comp, sel1]
  simp only [Option.bind_some, evF_prim, evF_const, prim_length, hk, prim_eq, beq_dec, decide_true]

theorem projAt_some (hq : DedupSpec defs reg) {k : Nat} {f : Form} {as : List Obj} {y : Obj} {cs : List Col}
    {rs : List Row} (hk : as.length ≠ k - 1) (ha : evF (argF k) (.q [.q as, y]) = some (colsO cs))
    (hu : (argF k).usesDedup = false) (hf : Ans defs reg f (.q [.q as, y]) (rowsO rs))
    (hc : ∀ c ∈ cs, c.on rs = true) (small : rs.length < 2 ^ 62) :
    Ans defs reg (projAtF k f) (.q [.q as, y]) (rowsO (ddS (rs.map (pick cs)))) := by
  refine .when hd rfl (b := false) ?_ (fun e => by cases e) fun _ => ?_
  · rw [evF_comp, evF_pair, evF_comp, sel1]
    simp only [Option.bind_some, evF_prim, evF_const, prim_length, prim_eq, beq_dec]
    simp [hk]
  · exact .comp hd (.pair hd (.pure hd hu ha) hf) (projF_run hd hq hc small)

end

/-! ## A query -/

theorem holdsF_plain (op : Join.Op) : (Compare.holdsF op).usesDedup = false := by
  cases op <;> decide

section
variable {defs : Defs} {reg : Reg} (hB : OnBase defs)
include hB

set_option maxRecDepth 4000 in
theorem ntoaB : defs["ntoa"]? = some L.«ntoa» ∧ defs["system:numtext"]? = some L.«system:numtext» := by
  have h : ∀ {k : String} {v : V}, coreTable[k]? = some v → defs[k]? = some v := by
    intro k v hv
    rcases hB k with he | ⟨hn, _⟩
    · rw [← he, hv]
    · rw [hv] at hn; cases hn
  constructor <;> refine h ?_ <;>
    (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- **A query is answered its rows.** Over a table that holds the rows of the fact types it names, the evaluation of a
query to its depth answers what the query means. -/
theorem evalF_run {ix : Obj} (hx : Named ix) {t : String → Option (List Row)} :
    ∀ (q : Query) (d : Nat) (out : List Row), (∀ k ∈ q.names, ∀ rs, t k = some rs → At ix k rs) →
      q.depth ≤ d → q.rows t = some out →
      Ans defs reg (evalF d) (.q [q.obj, ix]) (rowsO out) := by
  have hd := hB.coreDefs
  have hq : DedupSpec defs reg := dedupSpec hB.dedupDefs
  intro q
  induction q with
  | name k => exact fun d out ha _ h => name_run hd (ha k (List.mem_singleton_self k) out h) d
  | sel s c v ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [c.obj, v], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp [withValF, Form.usesDedup, colF_noDedup, firstOf]) (evF_withValF (on_of hc).1 fun r hr =>
          ⟨c.val r, (on_of hc).2 r hr, by rw [evF_prim, prim_eq, beq_dec]⟩))))
  | starts s c p ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    rw [Bool.and_eq_true] at hc
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [c.obj, .a p], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp only [withValF, Form.usesDedup, colF_noDedup, firstOf]; decide)
        (evF_withValF (texts_of hc.1).1 fun r hr => ⟨_, (texts_of hc.1).2 r hr, evF_startsP _ _ hc.2⟩))))
  | contains s c p ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    rw [Bool.and_eq_true] at hc
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [c.obj, .a p], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp only [withValF, Form.usesDedup, colF_noDedup, firstOf]; decide)
        (evF_withValF (texts_of hc.1).1 fun r hr => ⟨_, (texts_of hc.1).2 r hr, evF_containsP _ _ hc.2⟩))))
  | cmp s i j ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    rw [Bool.and_eq_true] at hc
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [i.obj, j.obj], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp [withColF, Form.usesDedup, colF_noDedup, firstOf, secondOf, holdsF_plain])
        (evF_withColF (texts_of hc.1).1 (texts_of hc.2).1 fun r hr => ⟨_, _, (texts_of hc.1).2 r hr,
          (texts_of hc.2).2 r hr, Compare.evF_holdsF .lt _ _⟩))))
  | startscol s i j ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hc
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [i.obj, j.obj], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp only [withColF, Form.usesDedup, colF_noDedup, firstOf, secondOf]; decide)
        (evF_withColF (texts_of hc.1.1).1 (texts_of hc.1.2).1 fun r hr => ⟨_, _, (texts_of hc.1.1).2 r hr,
          (texts_of hc.1.2).2 r hr, evF_startsP _ _ (hc.2 r hr)⟩))))
  | containscol s i j ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    obtain ⟨hc, _, rfl⟩ := given_some h
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hc
    refine node_run hd hx (srcs := [(s.obj, rs)]) rfl (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [.q [i.obj, j.obj], rowsO rs]) hd rfl rfl) (.pure hd
        (by simp only [withColF, Form.usesDedup, colF_noDedup, firstOf, secondOf]; decide)
        (evF_withColF (texts_of hc.1.1).1 (texts_of hc.1.2).1 fun r hr => ⟨_, _, (texts_of hc.1.1).2 r hr,
          (texts_of hc.1.2).2 r hr, evF_containsP _ _ (hc.2 r hr)⟩))))
  | proj s cs ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, onto, Option.map_eq_some_iff] at h
    obtain ⟨rs, hs, _, h, rfl⟩ := h
    obtain ⟨hc, small, rfl⟩ := given_some h
    exact node_run hd hx (srcs := [(s.obj, rs)]) rfl
      (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [colsO cs, rowsO rs]) hd rfl rfl)
        (projF_run hd hq (List.all_eq_true.mp hc) (by simpa using small))))
  | pairwith s v ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rs, hs, _, h, rfl⟩ := h
    obtain ⟨_, small, rfl⟩ := given_some h
    exact node_run hd hx (srcs := [(s.obj, rs)]) rfl
      (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := .q [v, rowsO rs]) hd rfl rfl)
        (pairwithF_run hd hq (by simpa using small))))
  | flat s ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rs, hs, o1, hm, _, h, rfl⟩ := h
    obtain ⟨_, small, rfl⟩ := given_some h
    exact node_run hd hx (srcs := [(s.obj, rs)]) rfl
      (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
      (opF_run hd rfl (.comp hd (.pure (v := rowsO rs) hd rfl rfl) (flatF_run hd hq hm small)))
  | join g h cs ihg ihh =>
    rintro (_ | d) out ha hl he
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨gs, hg, hs, hh, o1, h1, h2⟩ := he
    obtain ⟨hc, small, rfl⟩ := given_some h1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hc
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    have hj : ∀ as : List Obj, Ans defs reg (.comp (.prim "dedup") (.comp joinF (.pair src1 src2)))
        (.q [.q as, .q [rowsO gs, rowsO hs]]) (rowsO (ddS (joined gs hs))) := fun as =>
      once hd hq (.comp hd (.pure (v := .q [rowsO gs, rowsO hs]) hd rfl rfl)
        (.pure hd rfl (evF_joinF hc.1.1 hc.1.2 hc.2))) small
    refine node_run hd hx (srcs := [(g.obj, gs), (h.obj, hs)]) rfl (fun s hs' => ?_) (opF_run hd rfl ?_)
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ihg d gs (fun k hk => ha k (List.mem_append_left _ hk)) hl.1 hg
      · obtain rfl := List.mem_singleton.mp hs'
        exact ihh d hs (fun k hk => ha k (List.mem_append_right _ hk)) hl.2 hh
    · cases cs with
      | none =>
        cases h2
        exact projAt_none hd rfl (hj _)
      | some cs =>
        obtain ⟨_, h5, rfl⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨hc', _, rfl⟩ := given_some h5
        exact projAt_some hd hq (by simp) rfl rfl (hj _) (List.all_eq_true.mp hc')
          (Nat.lt_of_le_of_lt (ddS_len _) small)
  | joinon l r on cs ihl ihr =>
    rintro (_ | d) out ha hl he
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨ls, h1, rs, h2, o1, h3, h4⟩ := he
    obtain ⟨hc, small, rfl⟩ := given_some h3
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    have hj : ∀ (as : List Obj) (hon : evF (argF 4) (.q [.q as, .q [rowsO ls, rowsO rs]]) = some (onO on)),
        Ans defs reg (.comp (.prim "dedup") (.comp joinonF (.pair (argF 4) (.pair src1 src2))))
        (.q [.q as, .q [rowsO ls, rowsO rs]]) (rowsO (ddS (matched on ls rs))) := fun as hon =>
      once hd hq (.comp hd (.pair hd (.pure hd rfl hon) (.pure (v := .q [rowsO ls, rowsO rs]) hd rfl rfl))
        (.pure hd (by simp [joinonF, crossF, joinonOneF, withEachF, agreeF, eqAtF, keyedF, keyAtF, pairsOf, lOf, rOf,
          Form.usesDedup, colF_noDedup]) (evF_joinonF hc.1 hc.2))) small
    refine node_run hd hx (srcs := [(l.obj, ls), (r.obj, rs)]) rfl (fun s hs' => ?_) (opF_run hd rfl ?_)
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ihl d ls (fun k hk => ha k (List.mem_append_left _ hk)) hl.1 h1
      · obtain rfl := List.mem_singleton.mp hs'
        exact ihr d rs (fun k hk => ha k (List.mem_append_right _ hk)) hl.2 h2
    · cases cs with
      | none =>
        cases h4
        exact projAt_none hd rfl (hj _ rfl)
      | some cs =>
        obtain ⟨_, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
        obtain ⟨hc', _, rfl⟩ := given_some h5
        exact projAt_some hd hq (by simp) rfl rfl (hj _ rfl) (List.all_eq_true.mp hc')
          (Nat.lt_of_le_of_lt (ddS_len _) small)
  | minus l r ihl ihr =>
    rintro (_ | d) out ha hl he
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨ls, h1, rs, h2, h3⟩ := he
    obtain ⟨hc, _, rfl⟩ := given_some h3
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hc
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    refine node_run hd hx (srcs := [(l.obj, ls), (r.obj, rs)]) rfl (fun s hs' => ?_) (opF_run hd rfl
      (.comp hd (.pure (v := .q [rowsO ls, rowsO rs]) hd rfl rfl) (.pure hd rfl (evF_minusF hc.1.1 hc.1.2 hc.2))))
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ihl d ls (fun k hk => ha k (List.mem_append_left _ hk)) hl.1 h1
    · obtain rfl := List.mem_singleton.mp hs'
      exact ihr d rs (fun k hk => ha k (List.mem_append_right _ hk)) hl.2 h2
  | union l r ihl ihr =>
    rintro (_ | d) out ha hl he
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨ls, h1, rs, h2, h3⟩ := he
    obtain ⟨hc, _, rfl⟩ := given_some h3
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hc
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    refine node_run hd hx (srcs := [(l.obj, ls), (r.obj, rs)]) rfl (fun s hs' => ?_) (opF_run hd rfl
      (.comp hd (.pure (v := .q [rowsO ls, rowsO rs]) hd rfl rfl) (.pure hd rfl (evF_unionF hc.1.1 hc.1.2 hc.2))))
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ihl d ls (fun k hk => ha k (List.mem_append_left _ hk)) hl.1 h1
    · obtain rfl := List.mem_singleton.mp hs'
      exact ihr d rs (fun k hk => ha k (List.mem_append_right _ hk)) hl.2 h2
  | count s c ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      exact node_run hd hx (srcs := [(s.obj, rs)]) rfl
        (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
        (opF_run hd rfl (.comp hd (.pure (v := .q [c.obj, rowsO rs]) hd rfl rfl)
          (countF_run hd hq (ntoaB hB).1 (ntoaB hB).2 hB.dedupDefs hc.1 hc.2)))
    · cases h
  | fold f s c o ih =>
    rintro (_ | d) out ha hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hs, h⟩ := h
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine node_run hd hx (srcs := [(s.obj, rs)]) (by cases f <;> rfl)
        (by simpa using ih d rs ha (by simpa [Query.depth] using hl) hs)
        (opF_run hd (f := .comp (foldF f.form) twoArgs) (by cases f <;> rfl)
          (.comp hd (.pure (v := .q [.q [c.obj, o.obj], rowsO rs]) hd rfl rfl)
            (foldF_run hd hq hc.1.1 hc.1.2 hc.2 h)))
    · cases h

end

end Core.Ask
