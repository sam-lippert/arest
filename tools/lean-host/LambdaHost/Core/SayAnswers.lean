import LambdaHost.Core.AskMeaning
import LambdaHost.Core.ReadCommands
/-
HOW A FACT IS SPOKEN. say [fact type, row] speaks a row in each reading of its fact type, the primary and the alternate
ones: the words of the reading as Verbalization.render gives them, each value after the noun of the role it plays, by
the order in which that reading visits the roles (sayF_run). So a row is given once, in the order of the primary
reading, and each reading puts its values where it names their roles. A row with another number of values than the
reading has roles is not spoken in it. resource and synthesize speak the facts they show by this command.
-/
namespace Core.Serve
open Mu Algebra Reach

/-- A row spoken in a reading: the words before its first role, each value with the words up to the next, and those
after the last, the empty ones left out. -/
def spoken (u : Verbalization.Reading) (vs : List String) : List String :=
  let mids := u.mids.map between
  ([" ".intercalate u.head] ++ (List.range vs.length).flatMap (fun j =>
    [vs.getD j ""] ++ (if j + 1 < vs.length then [mids.getD j ""] else [])) ++
      [" ".intercalate u.tail]).filter (· != "")

/-- A reading as the index of say keeps it. -/
structure Saying where
  /-- its fact type -/
  ft : String
  /-- its name -/
  id : String
  /-- the roles in its order, counted from 0 in the primary reading's -/
  order : List Nat
  words : Verbalization.Reading

/-- The readings of a model, each fact type's primary one first. -/
def sayings (m : Bootstrap.Model) : List Saying :=
  (m.schema.fts.zip m.speech).flatMap fun (f, ft) =>
    ((f.primary :: f.alts.map Prod.fst).zip ft.readings).map fun (id, t) =>
      ⟨f.name, id, t.order, Verbalization.render ft t⟩

/-- The most roles a fact type of the model has. -/
def widest (m : Bootstrap.Model) : Nat := (m.speech.map (·.players.length)).foldl max 0

def Saying.fits (n : Nat) (s : Saying) : Bool :=
  0 < s.order.length && s.order.length ≤ n && s.order.all (· < s.order.length) &&
    s.words.mids.length + 1 == s.order.length

/-- Whether each reading visits the roles it has, one after another. The compile refuses an app where one does not. -/
def speakable (m : Bootstrap.Model) : Bool :=
  decide ((sayings m).length < 2 ^ 62) && (sayings m).all (·.fits (widest m))

/-- speakable, the most roles counted once. -/
def speakableFast (m : Bootstrap.Model) : Bool :=
  let all := sayings m
  let n := widest m
  decide (all.length < 2 ^ 62) && all.all (·.fits n)

@[csimp] theorem speakable_eq_speakableFast : @speakable = @speakableFast := rfl

/-- What say answers of a row: each reading of its fact type that has as many roles, by its name, and the row spoken in
it. -/
def said (m : Bootstrap.Model) (k : String) (vs : List String) : List (String × List String) :=
  (((sayings m).filter (·.ft == k)).filter fun s => s.order.length == vs.length).map fun s =>
    (s.id, spoken s.words (s.order.map (vs.getD · "")))

/-! ## A row in one reading -/

/-- What sayRowF reads of a reading. -/
def Saying.template (s : Saying) : Obj :=
  .q [.a s.ft, .a (" ".intercalate s.words.head), .q (s.words.mids.map fun m => .a (between m)),
    .a (" ".intercalate s.words.tail)]

theorem mapM_flatMap_some {α β γ : Type} {g : β → Option γ} {F : α → List β} {V : α → List γ} :
    ∀ L : List α, (∀ j ∈ L, (F j).mapM g = some (V j)) → (L.flatMap F).mapM g = some (L.flatMap V)
  | [], _ => rfl
  | j :: L, h => by
    rw [List.flatMap_cons, List.mapM_append, h j (List.mem_cons_self ..),
      mapM_flatMap_some L fun k hk => h k (List.mem_cons_of_mem _ hk), List.flatMap_cons]
    rfl

/-- The form for the number of values there are. -/
theorem pick_run (one : Nat → Form) (z : Form) {x : Obj} {len : Nat}
    (hx : evF (.comp (.prim "length") (.sel 1)) x = some (.n len)) : ∀ L : List Nat, ∀ k ∈ L, k + 1 = len →
      evF (L.foldr (fun m rest => .cond (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1))
        (.const (.n (m + 1))))) (one (m + 1)) rest) z) x = evF (one len) x
  | [], _, h, _ => absurd h (List.not_mem_nil)
  | m :: L, k, h, hk => by
    have ht : evF (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1)) (.const (.n (m + 1))))) x =
        some (tv (decide (len = m + 1))) := by
      rw [evF_comp, evF_pair, hx, evF_const]
      show prim "eq" (.q [.n len, .n (m + 1)]) = _
      rw [prim_eq]
      refine congrArg (fun b => some (tv b)) ?_
      rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq, Obj.n.injEq]
    rw [List.foldr_cons]
    by_cases he : len = m + 1
    · rw [evF_cond_T _ _ _ _ (by rw [ht, decide_eq_true he]; rfl), he]
    · rw [evF_cond_F _ _ _ _ (by rw [ht, decide_eq_false he]; rfl)]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hk.symm he
      · exact pick_run one z hx L k h hk

theorem evF_sayRow {n : Nat} {s : Saying} (vs : List String) (some_ : 0 < vs.length) (few : vs.length ≤ n)
    (gaps : s.words.mids.length + 1 = vs.length) :
    evF (sayRowF n) (.q [row vs, s.template]) = some (.q ((spoken s.words vs).map .a)) := by
  let x := Obj.q [row vs, s.template]
  let mids := s.words.mids.map between
  have hx : evF (.comp (.prim "length") (.sel 1)) x = some (.n vs.length) := by
    rw [evF_comp, show evF (.sel 1) x = some (row vs) from rfl, Option.bind_some, evF_prim]
    simp [row, prim]
  let parts : Nat → List Form := fun m => [.comp (.sel 2) (.sel 2)] ++ (List.range m).flatMap (fun j =>
    [.comp (.sel (j + 1)) (.sel 1)] ++ (if j + 1 < m then [.comp (.sel (j + 1)) (.comp (.sel 3) (.sel 2))] else [])) ++
      [.comp (.sel 4) (.sel 2)]
  have hv : ∀ j, j < vs.length → evF (.comp (.sel (j + 1)) (.sel 1)) x = some (.a (vs.getD j "")) := by
    intro j hj
    rw [evF_comp, show evF (.sel 1) x = some (.q (vs.map .a)) from rfl, Option.bind_some, evF_sel, Nat.add_sub_cancel,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  have hm : ∀ j, j + 1 < vs.length → evF (.comp (.sel (j + 1)) (.comp (.sel 3) (.sel 2))) x =
      some (.a (mids.getD j "")) := by
    intro j hj
    have hl : j < mids.length := by simp only [mids, List.length_map]; omega
    rw [evF_comp, show evF (.comp (.sel 3) (.sel 2)) x = some (.q (mids.map .a)) by
      simp only [mids, List.map_map]; rfl, Option.bind_some, evF_sel, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_eq_getElem hl, Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
      Option.getD_some]
  let texts := [" ".intercalate s.words.head] ++ (List.range vs.length).flatMap (fun j =>
    [vs.getD j ""] ++ (if j + 1 < vs.length then [mids.getD j ""] else [])) ++ [" ".intercalate s.words.tail]
  have all : (parts vs.length).mapM (evF · x) = some (texts.map .a) := by
    have mid := mapM_flatMap_some (g := fun f => evF f x) (F := fun j => [Form.comp (.sel (j + 1)) (.sel 1)] ++
        (if j + 1 < vs.length then [.comp (.sel (j + 1)) (.comp (.sel 3) (.sel 2))] else []))
      (V := fun j => [Obj.a (vs.getD j "")] ++ (if j + 1 < vs.length then [.a (mids.getD j "")] else []))
      (List.range vs.length) fun j hj => by
        have hj := List.mem_range.mp hj
        by_cases h : j + 1 < vs.length
        · simp only [h, ite_true, List.cons_append, List.nil_append, List.mapM_cons, List.mapM_nil, hv j hj, hm j h]
          rfl
        · simp only [h, ite_false, List.append_nil, List.mapM_cons, List.mapM_nil, hv j hj]
          rfl
    rw [show parts vs.length = [Form.comp (.sel 2) (.sel 2)] ++ (List.range vs.length).flatMap _ ++
      [Form.comp (.sel 4) (.sel 2)] from rfl, List.mapM_append, List.mapM_append, mid]
    simp only [texts, List.map_append, List.map_flatMap]
    have : (fun j => List.map Obj.a [vs.getD j ""] ++
        List.map Obj.a (if j + 1 < vs.length then [mids.getD j ""] else [])) =
        fun j => [Obj.a (vs.getD j "")] ++ (if j + 1 < vs.length then [.a (mids.getD j "")] else []) := by
      funext j; split <;> rfl
    rw [this]
    rfl
  have picked := pick_run (fun m => listF (parts m)) (.const (.q [])) hx (List.range n) (vs.length - 1)
    (List.mem_range.mpr (by omega)) (by omega)
  show (evF ((List.range n).foldr _ _) x).bind (evF (.filter _)) = _
  rw [picked, evF_listF, all, Option.map_some, Option.bind_some,
    filter_ev (b := (· != "")) fun t _ => by
      rw [evF_comp, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
      show (prim "eq" (.q [.a t, .a ""])).bind _ = _
      rw [prim_eq, Option.bind_some, evF_prim, prim_not]
      rfl]
  rfl

/-! ## The command -/

/-- A reading's row of the index: its fact type, its name, its roles counted from 1, and its words. -/
def Saying.obj (s : Saying) : Obj := .q [.a s.ft, .a s.id, .q (s.order.map fun i => .n (i + 1)), s.template]

theorem sayRowF_noDedup (n : Nat) : (sayRowF n).usesDedup = false := by
  have parts : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (listF fs).usesDedup = false := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons f fs ih =>
      intro h
      simp only [listF, Form.usesDedup, h f (List.mem_cons_self ..), ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
      rfl
  have pick : ∀ L : List Nat, (L.foldr (fun m rest => Form.cond (.comp (.prim "eq") (.pair (.comp (.prim "length")
      (.sel 1)) (.const (.n (m + 1))))) (listF ([.comp (.sel 2) (.sel 2)] ++ (List.range (m + 1)).flatMap (fun j =>
        [.comp (.sel (j + 1)) (.sel 1)] ++ (if j + 1 < m + 1 then [.comp (.sel (j + 1)) (.comp (.sel 3) (.sel 2))]
          else [])) ++ [.comp (.sel 4) (.sel 2)])) rest) (.const (.q []))).usesDedup = false := by
    intro L
    induction L with
    | nil => rfl
    | cons m L ih =>
      rw [List.foldr_cons]
      simp only [Form.usesDedup, ih, Bool.or_false, Bool.or_eq_false_iff]
      refine ⟨by decide, parts _ fun f hf => ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hf
      rcases hf with (rfl | ⟨j, _, rfl | hf⟩) | rfl
      · rfl
      · rfl
      · split at hf
        · obtain rfl := List.mem_singleton.mp hf; rfl
        · cases hf
      · rfl
  show (Form.comp _ _).usesDedup = false
  simp only [Form.usesDedup]
  rw [show Form.usesDedup ((List.range n).foldr _ _) = false from pick (List.range n)]
  rfl

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- say speaks a row in each reading of its fact type, whatever form gives it the readings. -/
theorem sayOver_run {m : Bootstrap.Model} (ok : speakable m = true) {T : Form}
    (given : ∀ x, Ans defs reg T x (sayTable m)) (db caller : Obj) (k : String) (vs : List String) (more : List Obj) :
    Ans defs reg (sayOver (widest m) T) (.q [db, caller, .q (.a k :: row vs :: more)])
      (.q ((said m k vs).map fun s => .q [.a s.1, .q (s.2.map .a)])) := by
  simp only [speakable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨few, fits⟩ := ok
  let X := Obj.q [db, caller, .q (.a k :: row vs :: more)]
  let n := widest m
  let tbl := Sql.keyed ((sayings m).map Saying.obj)
  have hrows : ((m.schema.fts.zip m.speech).flatMap fun (f, ft) =>
      ((f.primary :: f.alts.map Prod.fst).zip ft.readings).map fun (id, t) =>
        let u := Verbalization.render ft t
        let mids := u.mids.map fun m => Obj.a (between m)
        let template := Obj.q [.a f.name, .a (" ".intercalate u.head), .q mids, .a (" ".intercalate u.tail)]
        Obj.q [.a f.name, .a id, .q (t.order.map fun i => .n (i + 1)), template]) = (sayings m).map Saying.obj := by
    rw [sayings, List.map_flatMap]
    refine congrArg (fun g => (m.schema.fts.zip m.speech).flatMap g) (funext fun ⟨f, ft⟩ => ?_)
    rw [List.map_map]
    rfl
  let S := (sayings m).filter (·.ft == k)
  have table : sayTable m = tbl := by
    rw [sayTable]
    dsimp only
    rw [hrows]
    rfl
  have hT : Ans defs reg T X tbl := by
    rw [← table]
    exact given X
  have found : Ans defs reg (.comp (.prim "theta:at_key") (.pair (argF 1) T)) X (.q (S.map Saying.obj)) :=
    .op hd rfl (.pair hd (.pure (v := .a k) hd rfl rfl) hT)
      (Reach.keyed_find (sayings m) (fun s => .a s.ft)
        (fun s => [.a s.id, .q (s.order.map fun i => .n (i + 1)), s.template]) few (.a k))
  let enc := fun s : Saying => Obj.q [s.obj, row vs]
  have each_ : Ans defs reg (.comp (.prim "distr") (.pair (.comp (.prim "theta:at_key") (.pair (argF 1) T))
      (argF 2))) X (.q (S.map enc)) :=
    .op hd rfl (.pair hd found (.pure (v := row vs) hd rfl rfl)) (by
      rw [prim_distr, List.map_map]
      rfl)
  let order : Form := .comp (.sel 3) (.sel 1)
  let arity : Form := .comp (.prim "eq") (.pair (.comp (.prim "length") order) (.comp (.prim "length") (.sel 2)))
  have harity : ∀ s : Saying, evF arity (enc s) = some (tv (s.order.length == vs.length)) := by
    intro s
    have h1 : evF (.comp (.prim "length") order) (enc s) = some (.n s.order.length) := by
      rw [evF_comp, show evF order (enc s) = some (.q (s.order.map fun i => .n (i + 1))) from rfl, Option.bind_some,
        evF_prim]
      simp [prim]
    have h2 : evF (.comp (.prim "length") (.sel 2)) (enc s) = some (.n vs.length) := by
      rw [evF_comp, show evF (.sel 2) (enc s) = some (row vs) from rfl, Option.bind_some, evF_prim]
      simp [row, prim]
    rw [evF_comp, evF_pair, h1, h2]
    show prim "eq" (.q [.n s.order.length, .n vs.length]) = _
    rw [prim_eq]
    refine congrArg (fun b => some (tv b)) ?_
    rw [Bool.eq_iff_iff, DS.beq_iff, beq_iff_eq, Obj.n.injEq]
  let S' := S.filter fun s => s.order.length == vs.length
  let values : Form := .comp (.alpha (Ask.colF n)) (.comp (.prim "distr") (.pair order (.sel 2)))
  have hvalues : ∀ s ∈ S', evF values (enc s) = some (row (s.order.map (vs.getD · ""))) := by
    intro s hs
    obtain ⟨hs, ha⟩ := List.mem_filter.mp hs
    have ha : s.order.length = vs.length := by simpa using ha
    have hf := fits s (List.mem_filter.mp hs).1
    simp only [Saying.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨_, hn⟩, hi⟩, _⟩ := hf
    have h1 : evF (.comp (.prim "distr") (.pair order (.sel 2))) (enc s) =
        some (.q (s.order.map fun i => .q [.n (i + 1), row vs])) := by
      rw [evF_comp, show evF (.pair order (.sel 2)) (enc s) =
        some (.q [.q (s.order.map fun i => .n (i + 1)), row vs]) from rfl, Option.bind_some, evF_prim, prim_distr,
        List.map_map]
      rfl
    rw [evF_comp, h1, Option.bind_some, show row (s.order.map (vs.getD · "")) =
      .q (s.order.map fun i => .a (vs.getD i "")) by rw [row, List.map_map]; rfl]
    refine each_ev fun i hm => ?_
    have hlt : i < vs.length := ha ▸ hi i hm
    show evF (Ask.colF n) (.q [(⟨i, false⟩ : Ask.Col).obj, .q (vs.map .a)]) = _
    have hlow : i < n := Nat.lt_of_lt_of_le (hi i hm) hn
    rw [Ask.colF_at _ _ _ hlow, Ask.Col.of]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Function.comp_apply,
      List.getD_eq_getElem?_getD, Option.getD_some]
  have hwords : ∀ s ∈ S', evF (.pair (.comp (.sel 2) (.sel 1)) (.comp (sayRowF n)
      (.pair values (.comp (.sel 4) (.sel 1))))) (enc s) =
        some (.q [.a s.id, .q ((spoken s.words (s.order.map (vs.getD · ""))).map .a)]) := by
    intro s hs
    have hf := fits s (List.mem_filter.mp (List.mem_filter.mp hs).1).1
    simp only [Saying.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨h0, hn⟩, _⟩, hb⟩ := hf
    have h1 : evF (.pair values (.comp (.sel 4) (.sel 1))) (enc s) =
        some (.q [row (s.order.map (vs.getD · "")), s.template]) := by
      rw [evF_pair, hvalues s hs]; rfl
    rw [evF_pair, evF_comp (sayRowF n), h1, Option.bind_some, evF_sayRow _ (by simpa using h0) (by simpa using hn)
      (by simpa using hb)]
    rfl
  rw [said, List.map_map]
  refine .comp hd (.comp hd each_ (.pure hd rfl (filter_ev fun s _ => harity s))) (.pure hd ?_ (each_ev hwords))
  simp only [Form.usesDedup, sayRowF_noDedup, Ask.colF_noDedup]
  rfl

/-- **say speaks a row in each reading of its fact type.** -/
theorem sayF_run {m : Bootstrap.Model} (ok : speakable m = true) (db caller : Obj) (k : String) (vs : List String)
    (more : List Obj) :
    Ans defs reg (sayF m) (.q [db, caller, .q (.a k :: row vs :: more)])
      (.q ((said m k vs).map fun s => .q [.a s.1, .q (s.2.map .a)])) :=
  sayOver_run hd ok (fun _ => .const hd) db caller k vs more

/-- And so it does where a definition of its own holds the readings, which a compile can write again and leave every
other as it was (Worded). -/
theorem sayNamed_run {m : Bootstrap.Model} (ok : speakable m = true) {name : String} (called : primV name = .s name)
    (stands : Reach.Stands defs reg name (Form.const (sayTable m))) (db caller : Obj) (k : String) (vs : List String)
    (more : List Obj) :
    Ans defs reg (sayOver (widest m) (.prim name)) (.q [db, caller, .q (.a k :: row vs :: more)])
      (.q ((said m k vs).map fun s => .q [.a s.1, .q (s.2.map .a)])) :=
  sayOver_run hd ok (fun _ => .named called stands (.const hd)) db caller k vs more

end
end Core.Serve
