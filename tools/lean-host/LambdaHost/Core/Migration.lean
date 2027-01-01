import LambdaHost.Core.ReachRun
/-
A MIGRATION: what becomes of the facts that were entered of a fact type which the readings derive now. The readings say it
as facts (core.md, Migration): a Migration has a Fact Type as source and produces others as targets. The source is
derived from its targets, and that rule says how a fact of it is said in them: where Order was sold to Customer iff that
Order was placed by that Customer, the order that o-1 was sold to acme is the one that o-1 was placed by acme.

A compile carries what was entered into the store that it builds, and a fact of a source becomes what the legs of its
rule say of it (moveOf). So it still holds, and follows now (moved_back). No value of it is lost, as each stands in a
target. moved is what becomes of one fact, and movedF the form that does it (evF_movedF), which runs before the facts
are judged (beforeF): the constraints of the new readings judge what was moved as they judge what a caller enters. Every
fact of another fact type is carried as it stands (moved_other).
-/
namespace Core.Migration

/-- Where a value of a moved fact comes from: a position in the fact that there was, from 0, or the rule, which says it. -/
inductive Take where
  | at (i : Nat)
  | const (v : String)
deriving Repr, BEq, DecidableEq

/-- What the facts of a source become: the source with the number of its roles, and each target with where its values come
from. -/
structure Move where
  source : String
  width : Nat
  becomes : List (String × List Take)
deriving Repr, BEq, DecidableEq

def Take.sound (w : Nat) : Take → Bool
  | .at i => i < w
  | .const _ => true

def Take.of (vs : List String) : Take → String
  | .at i => vs.getD i ""
  | .const v => v

def Take.form : Take → Form
  | .at i => .sel (i + 2)
  | .const v => .const (.a v)

/-- Whether every position is one of the source's. -/
def Move.sound (m : Move) : Bool := m.becomes.all fun b => b.2.all (Take.sound m.width)

/-- Whether a fact is one of a move's source. -/
def Move.takes (m : Move) (f : Fact) : Bool := m.source == f.1 && m.width == f.2.length

/-- What becomes of a fact. -/
def moved (ms : List Move) (f : Fact) : List Fact :=
  match ms.find? (·.takes f) with
  | some m => m.becomes.map fun b => (b.1, b.2.map (Take.of f.2))
  | none => [f]

theorem moved_other {ms : List Move} {f : Fact} (h : ∀ m ∈ ms, m.source ≠ f.1) : moved ms f = [f] := by
  have : ms.find? (·.takes f) = none := by
    rw [List.find?_eq_none]
    intro m hm ht
    exact h m hm (by simpa using (Bool.and_eq_true_iff.mp ht).1)
  rw [moved, this]

/-- What becomes of a fact, as a form over the fact. -/
def movedF (ms : List Move) : Form :=
  ms.foldr (fun m rest =>
    .cond (.comp (.prim "eq") (.pair (listF [.sel 1, .prim "length"]) (.const (.q [.a m.source, .n (m.width + 1)]))))
      (listF (m.becomes.map fun b => listF (.const (.a b.1) :: b.2.map Take.form))) rest)
    (listF [.prim "id"])

theorem evF_become {f : Fact} {k : String} {ts : List Take} (h : ∀ t ∈ ts, t.sound f.2.length = true) :
    evF (listF (.const (.a k) :: ts.map Take.form)) f.obj = some (Fact.obj (k, ts.map (Take.of f.2))) := by
  have each : (ts.map Take.form).mapM (fun g => evF g f.obj) = some (ts.map fun t => Obj.a (t.of f.2)) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have one : evF t.form f.obj = some (Obj.a (t.of f.2)) := by
        cases t with
        | const v => rfl
        | «at» i =>
          have hi : i < f.2.length := by simpa [Take.sound] using h _ List.mem_cons_self
          simp [Take.form, Take.of, evF, Fact.obj, hi]
      simp only [List.map_cons, List.mapM_cons, one, ih fun j hj => h j (List.mem_cons_of_mem _ hj), Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
  rw [evF_listF, List.mapM_cons, evF_const, each]
  simp [Fact.obj]

theorem evF_movedF : ∀ {ms : List Move}, (∀ m ∈ ms, m.sound = true) → ∀ f : Fact,
    evF (movedF ms) f.obj = some (popObj (moved ms f))
  | [], _, f => by
    show evF (listF [.prim "id"]) f.obj = _
    rw [evF_listF]
    simp [evF, prim_id, moved, popObj]
  | m :: ms, h, f => by
    have test : evF (.comp (.prim "eq") (.pair (listF [.sel 1, .prim "length"])
        (.const (.q [.a m.source, .n (m.width + 1)])))) f.obj = some (tv (m.takes f)) := by
      have pair : evF (listF [.sel 1, .prim "length"]) f.obj = some (.q [.a f.1, .n (f.2.length + 1)]) := by
        rw [evF_listF]; simp [evF, Fact.obj, prim]
      rw [evF_comp, evF_pair, pair, evF_const]
      show prim "eq" (.q [.q [.a f.1, .n (f.2.length + 1)], .q [.a m.source, .n (m.width + 1)]]) = _
      rw [prim_eq]
      congr 2
      have same : Obj.beq (.q [.a f.1, .n (f.2.length + 1)]) (.q [.a m.source, .n (m.width + 1)]) =
          (f.1 == m.source && (f.2.length + 1 == m.width + 1)) := by
        simp [Obj.beq, Obj.beq.beqList]
      rw [same, Bool.eq_iff_iff]
      simp only [Move.takes, Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff]
      exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    show evF (.cond _ _ (movedF ms)) f.obj = _
    rw [Compare.evF_cond_tv test]
    by_cases ht : m.takes f = true
    · have wide : f.2.length = m.width := by
        have := (Bool.and_eq_true_iff.mp ht).2
        simpa using (beq_iff_eq.mp this).symm
      have sound := h m List.mem_cons_self
      rw [ite_eq_left ht, evF_listF]
      have all : (m.becomes.map fun b => listF (.const (.a b.1) :: b.2.map Take.form)).mapM
          (fun g => evF g f.obj) = some (m.becomes.map fun b => Fact.obj (b.1, b.2.map (Take.of f.2))) := by
        have bounds : ∀ b ∈ m.becomes, ∀ t ∈ b.2, t.sound f.2.length = true := by
          intro b hb t ht
          rw [wide]
          exact List.all_eq_true.mp (List.all_eq_true.mp sound b hb) t ht
        generalize m.becomes = bs at bounds
        induction bs with
        | nil => rfl
        | cons b bs ih =>
          simp only [List.map_cons, List.mapM_cons, evF_become (bounds b List.mem_cons_self),
            ih fun c hc => bounds c (List.mem_cons_of_mem _ hc), Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [all]
      simp [moved, ht, popObj]
    · rw [ite_eq_right ht, evF_movedF (fun n hn => h n (List.mem_cons_of_mem _ hn)) f]
      simp [moved, ht]

/-- Over ⟨database, caller, ⟨facts⟩⟩, what a compile carries: the same with what becomes of each fact. -/
def beforeF (ms : List Move) : Form :=
  listF [.sel 1, .sel 2, listF [.comp (.prim "concat") (.comp (.alpha (movedF ms)) (.comp (.sel 1) (.sel 3)))]]

/-- What is carried is what becomes of each fact, in their order. -/
theorem evF_beforeF {ms : List Move} (h : ∀ m ∈ ms, m.sound = true) (db who : Obj) (P : List Fact) :
    evF (beforeF ms) (.q [db, who, .q [popObj P]]) = some (.q [db, who, .q [popObj (P.flatMap (moved ms))]]) := by
  have all : evF (.alpha (movedF ms)) (popObj P) = some (.q ((P.map fun f => (moved ms f).map Fact.obj).map .q)) := by
    rw [popObj, Reach.each_ev (out := fun f => popObj (moved ms f)) fun f _ => evF_movedF h f, List.map_map]
    rfl
  have args : evF (.comp (.sel 1) (.sel 3)) (.q [db, who, .q [popObj P]]) = some (popObj P) := by simp [evF]
  have carried : evF (.comp (.prim "concat") (.comp (.alpha (movedF ms)) (.comp (.sel 1) (.sel 3))))
      (.q [db, who, .q [popObj P]]) = some (popObj (P.flatMap (moved ms))) := by
    rw [evF_comp, evF_comp, args, Option.bind_some, all, Option.bind_some]
    show prim "concat" _ = _
    rw [prim_concat, popObj, List.map_flatMap, List.flatMap_def]
  rw [beforeF, evF_listF]
  simp only [List.mapM_cons, List.mapM_nil, evF_listF, carried]
  simp [evF]

/-! ### What a rule says of a fact that was entered -/

/-- The value of an argument of a leg, in a fact of the consequent. -/
def takeOf (out : List Join.Arg) : Join.Arg → Take
  | .val v => .const v
  | a => .at (out.idxOf a)

/-- What a rule makes of an entered fact of its consequent: what each of its legs says of it. None where the legs say
more or less than that fact: where a leg is denied or is of no target, where values are compared, where the consequent
says a value itself or one variable twice, where a leg's variable is not the consequent's, or where one of the
consequent's is in no leg. -/
def moveOf (targets : List String) (r : Join.JRule) : Option Move :=
  if r.cmps = [] ∧ r.out.Nodup ∧ (∀ a ∈ r.out, (match a with | .var _ => true | _ => false) = true) ∧
      (∀ l ∈ r.legs, l.neg = false ∧ l.ft ∈ targets ∧ ∀ a ∈ l.args, (match a with | .var _ => r.out.contains a | _ => true) = true) ∧
      (∀ a ∈ r.out, ∃ l ∈ r.legs, a ∈ l.args) then
    some { source := r.head, width := r.out.length, becomes := r.legs.map fun l => (l.ft, l.args.map (takeOf r.out)) }
  else none

private theorem mem_vars {i : Nat} {as : List Join.Arg} : i ∈ Join.vars as ↔ Join.Arg.var i ∈ as := by
  simp only [Join.vars, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | var j => simp only [Option.some.injEq] at h; exact h ▸ ha
    | val v => cases h
  · exact fun h => ⟨_, h, rfl⟩

theorem moveOf_sound {ts : List String} {r : Join.JRule} {m : Move} (h : moveOf ts r = some m) : m.sound = true := by
  unfold moveOf at h
  split at h
  · next hc =>
    obtain rfl := (Option.some.inj h).symm
    simp only [Move.sound, List.all_eq_true, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩ _ ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    have hv := (hc.2.2.2.1 l hl).2.2 a ha
    cases a with
    | val v => rfl
    | var i => simpa [takeOf, Take.sound, List.idxOf_lt_length_iff] using hv
  · cases h

/-- What was entered of a source holds still: it follows, by the rule, from what it became. -/
theorem moved_back {ts : List String} {r : Join.JRule} {m : Move} (h : moveOf ts r = some m) {vs : List String}
    (hw : vs.length = r.out.length) {P : List Fact} (hP : ∀ g ∈ moved [m] (r.head, vs), g ∈ P) :
    (r.head, vs) ∈ Join.derive P r := by
  unfold moveOf at h
  split at h
  · next hc =>
    obtain ⟨hcmp, hnd, hvar, hleg, hall⟩ := hc
    obtain rfl := (Option.some.inj h).symm
    have hpos : Join.Positive r := fun l hl => (hleg l hl).1
    have hsafe : Join.Safe r := by
      refine ⟨fun i hi => ?_, fun c hcm => by rw [hcmp] at hcm; cases hcm⟩
      obtain ⟨l, hl, ha⟩ := hall _ (mem_vars.mp hi)
      exact ⟨l, hl, mem_vars.mpr ha⟩
    refine (Join.mem_derive hpos hsafe _).mpr ⟨fun v => vs.getD (r.out.idxOf (.var v)) "", ?_, ?_, ?_⟩
    · intro l hl
      apply hP
      have args : l.args.map (Join.ev fun v => vs.getD (r.out.idxOf (.var v)) "") =
          (l.args.map (takeOf r.out)).map (Take.of vs) := by
        rw [List.map_map]
        refine List.map_congr_left fun a _ => ?_
        cases a <;> rfl
      rw [args]
      simp only [moved, List.find?_cons, Move.takes, beq_self_eq_true, hw, Bool.and_self, List.mem_map]
      exact ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    · intro c hcm; rw [hcmp] at hcm; cases hcm
    · refine Prod.ext rfl (List.ext_getElem (by simpa using hw) fun i h1 h2 => ?_)
      have hi : i < r.out.length := by simpa using h2
      have := hvar r.out[i] (List.getElem_mem hi)
      rw [List.getElem_map]
      cases ho : r.out[i] with
      | val v => rw [ho] at this; cases this
      | var v =>
        have at_ : r.out.idxOf (.var v) = i := by rw [← ho]; exact hnd.idxOf_getElem i hi
        show vs[i] = vs.getD (r.out.idxOf (.var v)) ""
        rw [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  · cases h

/-- The moves that the readings' Migrations ask for, ⟨source, target⟩ each, by the rules of the sources; with what stands
in the way of each other. A source that is still entered keeps its facts. -/
def plan (entered : String → Bool) (rulesOf : String → List Join.JRule) (pairs : List (String × String)) :
    List Move × List String :=
  let found := (pairs.map (·.1)).eraseDups.map fun s =>
    let targets := (pairs.filter (·.1 == s)).map (·.2)
    if entered s then (none, s!"{s} is entered as before")
    else match rulesOf s with
      | [r] => match moveOf targets r with
        | some m => if targets.all fun t => entered t && r.legs.any (·.ft == t) then (some m, "")
          else (none, s!"{s} does not follow from each of its targets, each of them entered")
        | none => (none, s!"the rule of {s} does not say each of its values in a target, and nothing else")
      | [] => (none, s!"no rule derives {s} from a target")
      | _ => (none, s!"more than one rule derives {s}")
  (found.filterMap (·.1), (found.map (·.2)).filter (· != ""))
end Core.Migration
