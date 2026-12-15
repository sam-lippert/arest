import LambdaHost.Core.JoinForm
import LambdaHost.Core.UCv
/-
THE COMMAND, COMPILED: THEOREM 1 OF THE PAPER OVER THE CORE'S FORMS. create takes ⟨P, I⟩, the population and the input
facts, resolves P' = P ++ I, derives n rounds of the schema's rules over it (each round the population followed by every
rule's derived facts, each rule a join of any number of legs, Core.JoinCore), and validates the result: each uniqueness
constraint by its verdict (Core.UCv: the facts of its type without repeats hold as many keys as facts, in applications
linear in the population in Core.Cost's count, which counts a dedup as one, where answering every violating pair is
quadratic), each mandatory constraint by whether it answers no violation, and each membership test by whether its join
answers no binding over the population beside the schema's literal relations, the facts the schema states itself (a
value constraint's possible values), which a round neither derives nor stores and a test reads in place of the
population's facts of their fact types, so a population or an input holding such facts does not add to a relation
(withLits). Where every check passes it commits ⟨P'', T⟩, and otherwise answers ⟨P, F⟩, the state as it was.
Each stage is a form, and the whole command is one form (createF). The app runs create with closing in place of n rounds
(Core.Close: createWV), which adds each derived fact once, in the round that first derives it, where n rounds hold a
derived fact once for each way each round derives it.

The schema's uniqueness and mandatory constraints are over binary fact types: every position they constrain is one of
the two, and the facts of every fact type they are over have two values (BinOn, over binFTs), while a fact of any other
type has as many values as it has. Every rule's consequent has two arguments, so a derivation round keeps that
(iter_binOn). A rule's comparisons are tests on the rows its legs join, each the order Join.compareVal says
(Core.Compare.holdsF). A membership test asks nothing of arity: its form answers its join's bindings over any population
(JoinForm.compileJR_correct), and a schema that states literal relations gives each test's form the population without
its facts of the fact types of the literal facts the test reads, then those facts (dropLitsF_correct, overLits_correct),
which derive what all of the schema's would (derive_litsFor).

Proved.
  step_correct: a derivation round as a form is the population followed by every rule's derived facts.
  iter_correct: n rounds as a form are n rounds of the specification.
  valid_correct: validity as a form is whether every constraint's violations are empty, each uniqueness constraint
    asked by its verdict.
  prep_correct: the rounds as a form, over the population and the input joined, beside the population as it was.
  create_correct: the command as a form commits exactly when the specification's validation passes, with exactly the
    derived population, and otherwise answers the population as it was.
-/
namespace Core

/-- A schema: its uniqueness constraints ⟨fact type, positions⟩ and its mandatory constraints ⟨played roles, fact type,
position⟩, each over binary fact types, its rules, its membership tests, each a join whose answers are the bindings that
offend it (Definition 6's violations), its consequent the binding reported, and its literal relations, the facts it
states itself, which its tests read beside the population: constants entering as literal relations, as a value
constraint's possible values do. -/
structure CSchema where
  ucs : List (String × List Nat)
  mcs : List (List (String × Nat) × String × Nat)
  rules : List Join.JRule
  tests : List Join.JRule := []
  lits : List Fact := []

/-- Every fact of a fact type in B has two values; a fact of any other type has as many as it has. -/
def BinOn (B : List String) (P : List Fact) : Prop := ∀ f ∈ P, f.1 ∈ B → f.2.length = 2

/-- The fact types the schema's uniqueness and mandatory constraints are over, whose facts validation reads as pairs:
each uniqueness constraint's, and each mandatory constraint's and the roles it covers. A membership test's are not among
them: its form reads facts of any arity. -/
def CSchema.binFTs (S : CSchema) : List String :=
  S.ucs.map (·.1) ++ S.mcs.flatMap fun m => m.2.1 :: m.1.map (·.1)

/-- Rules a round of forms runs: each derives binary facts. -/
def RulesWF (R : List Join.JRule) : Prop := ∀ r ∈ R, r.out.length = 2

/-- Every constrained position is one of the two, and every rule is one a round of forms runs. -/
def WF (S : CSchema) : Prop :=
  (∀ u ∈ S.ucs, ∀ k ∈ u.2, k < 2) ∧ (∀ m ∈ S.mcs, (∀ fp ∈ m.1, fp.2 < 2) ∧ m.2.2 < 2) ∧ RulesWF S.rules

/-- Every rule and membership test lists its said legs first (Join.saidFirst), the order a schema population's joins
are read in, and every test's said legs bind each variable its consequent or a comparison reads, so the bindings it
answers are Definition 6's violations (Core.Families: mem_denialViol). -/
def JoinsWF (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) ∧
    ∀ q ∈ S.tests, Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) }

/-! ## The specification -/

def stepSpec (R : List Join.JRule) (P : List Fact) : List Fact := P ++ R.flatMap (Join.derive P)
def iterSpec (R : List Join.JRule) (n : Nat) (P : List Fact) : List Fact := n.repeat (stepSpec R) P

/-- The population a membership test reads beside the literal facts L: the population's facts of no fact type a
literal fact of L is of, then L. A literal relation is the schema's, so facts of its fact type that a population or an
input holds do not add to it. -/
def withLits (L P : List Fact) : List Fact := P.filter (fun f => !L.any fun g => g.1 == f.1) ++ L

theorem mem_withLits {L P : List Fact} {f : Fact} :
    f ∈ withLits L P ↔ (f ∈ P ∧ ∀ g ∈ L, g.1 ≠ f.1) ∨ f ∈ L := by
  simp only [withLits, List.mem_append, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ne_eq]

theorem withLits_nil (P : List Fact) : withLits [] P = P := by simp [withLits]

/-- Valid: no uniqueness or mandatory constraint has a violation, and no membership test's join answers a binding over
the population beside the schema's literal relations (withLits). -/
def validSpec (S : CSchema) (P : List Fact) : Bool :=
  S.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) && S.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty) &&
    S.tests.all fun q => (Join.derive (withLits S.lits P) q).isEmpty

/-- What create answers: the derived population and T, or the population as it was and F. -/
def createSpec (S : CSchema) (n : Nat) (P I : List Fact) : Obj :=
  let P'' := iterSpec S.rules n (P ++ I)
  if validSpec S P'' then .q [popObj P'', T] else .q [popObj P, F]

/-! ## The forms -/

def stepF (R : List Join.JRule) : Form :=
  .comp (.prim "concat") (.pair (.prim "id") (catF (R.map JoinForm.compileJR)))

/-- Every form true. -/
def andAllF : List Form → Form
  | [] => .const T
  | f :: fs => and2 f (andAllF fs)

/-- The literal facts a test reads: the schema's literal facts of the fact types its legs say or deny. -/
def litsFor (S : CSchema) (q : Join.JRule) : List Fact := S.lits.filter fun f => q.legs.any fun l => l.ft == f.1

/-- The fact types of the literal facts L, each once. -/
def litKeys (L : List Fact) : List String := (L.map (·.1)).eraseDups

/-- The population's facts of no fact type among keys. -/
def dropLitsF (keys : List String) : Form :=
  .filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1) (.const (.q (keys.map .a))))))

/-- A form over the population beside the literal facts the test q reads: the population without its facts of their
fact types, then those facts; the form itself where q reads none. -/
def overLits (S : CSchema) (q : Join.JRule) (f : Form) : Form :=
  if (litsFor S q).isEmpty then f
  else .comp f (.comp (.prim "concat") (.pair (dropLitsF (litKeys (litsFor S q))) (.const (popObj (litsFor S q)))))

/-- Validation: each uniqueness constraint's verdict, each mandatory constraint answering no violation, and each
membership test answering no binding over the population beside the literal relations (withLits). -/
def validF (S : CSchema) : Form :=
  andAllF ((S.ucs.map fun u => compileUCv u.1 u.2) ++
    (S.mcs.map fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2)) ++
      S.tests.map fun q => Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)))

def createF (S : CSchema) (n : Nat) : Form :=
  .comp (.cond (.comp (validF S) (.sel 1)) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F)))
    (.pair (.comp (.iter n (stepF S.rules)) (.comp (.prim "concat") (.pair (.sel 1) (.sel 2)))) (.sel 1))

/-! ## Why it is right -/

theorem popObj_append (P Q : List Fact) : popObj (P ++ Q) = .q ((P.map Fact.obj) ++ (Q.map Fact.obj)) := by
  simp [popObj]

theorem litKeys_contains (L : List Fact) (x : String) : (litKeys L).contains x = L.any fun g => g.1 == x := by
  apply Bool.eq_iff_iff.mpr
  simp only [litKeys, List.contains_iff_mem, List.mem_eraseDups, List.mem_map, List.any_eq_true, beq_iff_eq]

theorem atoms_any_beq (keys : List String) (x : String) :
    (keys.map Obj.a).any (Obj.beq (.a x)) = keys.contains x := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.any_cons, ih, List.contains_cons, beq_atoms]

/-- The drop form keeps the population's facts of no fact type among the keys. -/
theorem dropLitsF_correct (keys : List String) (P : List Fact) :
    evF (dropLitsF keys) (popObj P) = some (popObj (P.filter fun f => !keys.contains f.1)) := by
  have hm : ∀ f : Fact, evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1)
      (.const (.q (keys.map .a)))))) (Fact.obj f) = some (tv !keys.contains f.1) := by
    intro f
    rw [evF_comp, evF_comp, evF_pair, Fact.obj, evF_sel, evF_const]
    simp only [List.getElem?_cons_zero, Nat.sub_self, Option.bind_some, evF_prim]
    rw [show prim "member" (.q [.a f.1, .q (keys.map .a)]) = some (tv ((keys.map Obj.a).any (Obj.beq (.a f.1))))
      by simp [prim], atoms_any_beq, Option.bind_some, evF_prim, prim_not]
  unfold dropLitsF popObj
  rw [evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hm]; rfl)]
  simp only [List.filter_map, Function.comp_def, hm, holds_tv]

/-- A form over a test's literal facts reads the population beside the literal facts the test reads. -/
theorem overLits_correct (S : CSchema) (q : Join.JRule) (f : Form) (P : List Fact) :
    evF (overLits S q f) (popObj P) = evF f (popObj (withLits (litsFor S q) P)) := by
  unfold overLits
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, withLits_nil]
  · rw [evF_comp, evF_comp, evF_pair, dropLitsF_correct, Option.bind_some, evF_const, Option.bind_some,
      Option.bind_some, evF_prim, show popObj (P.filter fun f => !(litKeys (litsFor S q)).contains f.1) =
        Obj.q ((P.filter fun f => !(litKeys (litsFor S q)).contains f.1).map Fact.obj) from rfl,
      show popObj (litsFor S q) = Obj.q ((litsFor S q).map Fact.obj) from rfl, prim_concat2, Option.bind_some]
    simp only [withLits, popObj, List.map_append, litKeys_contains]

/-- A test derives over the population beside the literal facts it reads what it derives beside all the schema's: it
reads no other literal fact, and of each fact type it reads, the one holds a literal fact where the other does. -/
theorem derive_litsFor (S : CSchema) (q : Join.JRule) (P : List Fact) :
    Join.derive (withLits (litsFor S q) P) q = Join.derive (withLits S.lits P) q := by
  apply Join.derive_congr
  intro l hl
  have hk : ((litsFor S q).any fun g => g.1 == l.ft) = (S.lits.any fun g => g.1 == l.ft) := by
    apply Bool.eq_iff_iff.mpr
    simp only [litsFor, List.any_eq_true, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨g, ⟨hg, _⟩, he⟩ => ⟨g, hg, he⟩, fun ⟨g, hg, he⟩ => ⟨g, ⟨hg, l, hl, he.symm⟩, he⟩⟩
  have hl' : (litsFor S q).filter (fun g => g.1 == l.ft) = S.lits.filter (fun g => g.1 == l.ft) := by
    unfold litsFor
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    by_cases he : g.1 = l.ft
    · simp [he]
      exact ⟨l, hl, rfl⟩
    · simp [he]
  have hp : (P.filter fun f => !(litsFor S q).any fun g => g.1 == f.1).filter (fun f => f.1 == l.ft) =
      (P.filter fun f => !S.lits.any fun g => g.1 == f.1).filter (fun f => f.1 == l.ft) := by
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases he : f.1 = l.ft
    · rw [he, hk]
    · have hb : (f.1 == l.ft) = false := by simp [he]
      simp [hb]
  simp only [ofType, withLits, List.filter_append, List.map_append, hl', hp]

/-- A test reads the same beside two lists of literal facts that hold the same facts of each fact type a leg of it
reads. -/
theorem derive_withLits {P A B : List Fact} {q : Join.JRule}
    (h : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ A ↔ (l.ft, v) ∈ B) :
    ∀ f, f ∈ Join.derive (withLits A P) q ↔ f ∈ Join.derive (withLits B P) q := by
  have hk : ∀ l ∈ q.legs, (∀ g ∈ A, g.1 ≠ l.ft) ↔ (∀ g ∈ B, g.1 ≠ l.ft) := by
    intro l hl
    constructor
    · intro hA g hg he
      obtain ⟨ft, v⟩ := g
      simp only at he
      subst he
      exact hA _ ((h l hl v).mpr hg) rfl
    · intro hB g hg he
      obtain ⟨ft, v⟩ := g
      simp only at he
      subst he
      exact hB _ ((h l hl v).mp hg) rfl
  have e : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ withLits A P ↔ (l.ft, v) ∈ withLits B P := by
    intro l hl v
    rw [mem_withLits, mem_withLits, hk l hl, h l hl v]
  intro f
  exact ⟨fun hf => (Join.derive_on e).1 f hf, fun hf => (Join.derive_on e).2 f hf⟩

/-- Concatenating what the forms answer, for any lists. -/
theorem cat_obj (x : Obj) : ∀ fs : List (Form × List Obj), (∀ fv ∈ fs, evF fv.1 x = some (.q fv.2)) →
    evF (catF (fs.map Prod.fst)) x = some (.q (fs.flatMap Prod.snd))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, catF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      cat_obj x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [List.flatMap_cons]

theorem binOn_binary {B : List String} {P : List Fact} (h : BinOn B P) {ft : String} (hft : ft ∈ B) : Binary P ft := by
  intro v hv
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at hv
  obtain ⟨f, ⟨hf, he⟩, rfl⟩ := hv
  exact h f hf (he ▸ hft)

theorem binOn_arity {B : List String} {P : List Fact} (h : BinOn B P) {ft : String} (hft : ft ∈ B) (k : Nat)
    (hk : k < 2) : Arity P ft k := by
  intro r hr
  rw [binOn_binary h hft r hr]
  exact hk

theorem binOn_mono {B C : List String} {P : List Fact} (hCB : ∀ x ∈ C, x ∈ B) (h : BinOn B P) : BinOn C P :=
  fun f hf hc => h f hf (hCB _ hc)

theorem binOn_tail {x : String} {B : List String} {P : List Fact} (h : BinOn (x :: B) P) : BinOn B P :=
  binOn_mono (fun _ hy => List.mem_cons_of_mem _ hy) h

/-- BinOn, decided. -/
def binOnB (B : List String) (P : List Fact) : Bool := P.all fun f => !B.contains f.1 || f.2.length == 2

theorem binOnB_iff (B : List String) (P : List Fact) : binOnB B P = true ↔ BinOn B P := by
  simp only [binOnB, BinOn, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h f hf hb
    rcases h f hf with h | h
    · rw [List.contains_iff_mem.mpr hb] at h; cases h
    · exact h
  · intro h f hf
    by_cases hb : f.1 ∈ B
    · exact Or.inr (h f hf hb)
    · exact Or.inl (Bool.eq_false_iff.mpr fun hc => hb (List.contains_iff_mem.mp hc))

theorem binOn_append {B : List String} {P Q : List Fact} (hP : BinOn B P) (hQ : BinOn B Q) : BinOn B (P ++ Q) := by
  intro f hf hb
  rcases List.mem_append.mp hf with hf | hf
  · exact hP f hf hb
  · exact hQ f hf hb

theorem step_correct (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) :
    evF (stepF R) (popObj P) = some (popObj (stepSpec R P)) := by
  have hc := cat_obj (popObj P) (R.map fun r => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      exact JoinForm.compileJR_correct P r)
  rw [List.map_map] at hc
  rw [stepF, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some]
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj)) =
      JoinForm.compileJR := rfl
  rw [hfst] at hc
  rw [hc]
  simp only [Option.bind_some]
  rw [evF_prim, show popObj P = Obj.q (P.map Fact.obj) from rfl, prim_concat2, stepSpec, popObj_append]
  simp [List.flatMap_map, List.map_flatMap]

/-- A derived fact is of the rule's consequent, with a value for each of its arguments. -/
theorem derive_shape {P : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.derive P r) :
    f.1 = r.head ∧ f.2.length = r.out.length := by
  simp only [Join.derive, List.mem_filterMap] at h
  obtain ⟨e, _, he⟩ := h
  split at he
  · cases hm : r.out.mapM (Join.inst e) with
    | none => rw [hm] at he; cases he
    | some vs =>
      rw [hm] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨rfl, JoinForm.mapM_length hm⟩
  · cases he

theorem step_binOn {B : List String} (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) (h : BinOn B P) :
    BinOn B (stepSpec R P) := by
  intro f hf hb
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf hb
  · obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
    rw [(derive_shape hf).2, hR r hr]

theorem iter_binOn {B : List String} (R : List Join.JRule) (hR : RulesWF R) :
    ∀ (n : Nat) (P : List Fact), BinOn B P → BinOn B (iterSpec R n P)
  | 0, _, h => h
  | n + 1, P, h => step_binOn R hR _ (iter_binOn R hR n P h)

theorem uc_binFTs {S : CSchema} {u : String × List Nat} (hu : u ∈ S.ucs) : u.1 ∈ S.binFTs :=
  List.mem_append_left _ (List.mem_map_of_mem hu)

theorem mc_binFTs {S : CSchema} {m : List (String × Nat) × String × Nat} (hm : m ∈ S.mcs) : m.2.1 ∈ S.binFTs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_self⟩)

theorem mc_role_binFTs {S : CSchema} {m : List (String × Nat) × String × Nat} (hm : m ∈ S.mcs)
    {fp : String × Nat} (hfp : fp ∈ m.1) : fp.1 ∈ S.binFTs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_of_mem _ (List.mem_map_of_mem hfp)⟩)

theorem iter_correct (R : List Join.JRule) (hR : RulesWF R) : ∀ (n : Nat) (P : List Fact),
    evF (.iter n (stepF R)) (popObj P) = some (popObj (iterSpec R n P))
  | 0, _ => rfl
  | n + 1, P => by
    rw [evF_iter_succ, iter_correct R hR n P, Option.bind_some, step_correct R hR]
    rfl

/-- Every form answering a truth value: their conjunction. -/
theorem andAll_correct (x : Obj) : ∀ fs : List (Form × Bool), (∀ fb ∈ fs, evF fb.1 x = some (tv fb.2)) →
    evF (andAllF (fs.map Prod.fst)) x = some (tv (fs.all Prod.snd))
  | [], _ => rfl
  | fb :: fs, h => by
    rw [List.map_cons, andAllF, and2, evF_comp, evF_pair, h fb (by simp), Option.bind_some,
      andAll_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_and]
    simp [List.all_cons]

theorem valid_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P) :
    evF (validF S) (popObj P) = some (tv (validSpec S P)) := by
  have ha := andAll_correct (popObj P)
    ((S.ucs.map fun u => (compileUCv u.1 u.2, (ucSpec P u.1 u.2).isEmpty)) ++
      (S.mcs.map fun m => (Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)) ++
        (S.tests.map fun q => (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)),
          (Join.derive (withLits S.lits P) q).isEmpty)))
    (by
      intro fb hfb
      rcases List.mem_append.mp hfb with hum | ht
      · rcases List.mem_append.mp hum with hu | hm
        · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hu
          exact compileUCv_correct P u.1 u.2 fun r hr k hk => binOn_arity h (uc_binFTs hu') k (hS.1 u hu' k hk) r hr
        · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
          have hw := hS.2.1 m hm'
          rw [evF_comp, compileMC_correct P m.1 m.2.1 m.2.2
            (fun fp hfp => binOn_arity h (mc_role_binFTs hm' hfp) _ (hw.1 fp hfp))
            (binOn_arity h (mc_binFTs hm') _ hw.2), Option.bind_some, evF_prim, prim_null]
          simp
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
        rw [evF_comp, overLits_correct, JoinForm.compileJR_correct (withLits (litsFor S q) P) q, derive_litsFor,
          Option.bind_some, evF_prim, prim_null]
        simp)
  simp only [List.map_append, List.map_map] at ha
  rw [validF]
  have e1 : (Prod.fst ∘ fun u : String × List Nat => (compileUCv u.1 u.2, (ucSpec P u.1 u.2).isEmpty)) =
      fun u => compileUCv u.1 u.2 := rfl
  have e2 : (Prod.fst ∘ fun m : List (String × Nat) × String × Nat => (Form.comp (.prim "null")
      (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)) =
      fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2) := rfl
  have e3 : (Prod.fst ∘ fun q : Join.JRule => (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)),
      (Join.derive (withLits S.lits P) q).isEmpty)) =
      fun q => Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)) := rfl
  rw [e1, e2, e3] at ha
  rw [ha, validSpec]
  simp [List.all_append, List.all_map, Function.comp_def, Bool.and_assoc]

/-- What create's commit is given: the population the rounds derive from the population and the input, and the
population as it was. -/
theorem prep_correct (R : List Join.JRule) (hR : RulesWF R) (n : Nat) (P I : List Fact) :
    evF (.pair (.comp (.iter n (stepF R)) (.comp (.prim "concat") (.pair (.sel 1) (.sel 2)))) (.sel 1))
      (.q [popObj P, popObj I]) = some (.q [popObj (iterSpec R n (P ++ I)), popObj P]) := by
  rw [evF_pair, evF_comp, evF_comp, evF_pair]
  simp only [evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
  have h1 : ([popObj P, popObj I])[1]? = some (popObj I) := rfl
  rw [h1, Option.bind_some, Option.bind_some, popObj, popObj, evF_prim, prim_concat2, ← List.map_append,
    ← popObj]
  simp only [Option.bind_some]
  rw [iter_correct R hR n (P ++ I)]
  simp

/-- Theorem 1 over the core's forms: create commits exactly the derived population when it validates, and otherwise
leaves the population as it was. -/
theorem create_correct (S : CSchema) (hS : WF S) (n : Nat) (P I : List Fact) (h : BinOn S.binFTs (P ++ I)) :
    evF (createF S n) (.q [popObj P, popObj I]) = some (createSpec S n P I) := by
  have hP'' := iter_binOn S.rules hS.2.2 n (P ++ I) h
  rw [createF, evF_comp, prep_correct S.rules hS.2.2 n P I, Option.bind_some, createSpec]
  by_cases hv : validSpec S (iterSpec S.rules n (P ++ I)) = true
  · rw [evF_cond_T]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ hP'', hv]
      rfl
  · rw [evF_cond_F]
    · simp [evF_pair, evF_sel, evF_const, hv, popObj]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ hP'']
      simp [hv, tv, F]

end Core
