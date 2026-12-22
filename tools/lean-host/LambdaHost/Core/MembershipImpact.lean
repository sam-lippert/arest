import LambdaHost.Core.MachineReads
import LambdaHost.Core.JoinSlice

/-! Distinguish a read of "instance of some Object Type" from a read of
"instance of 'Role'". The relation is the same. The latter leg cannot
change when every edited membership names another type. Never discard the
whole rule. A different leg could still invalidate its conclusion. -/
namespace Core.MembershipImpact

def fixed (ik : String) (l : Join.Leg) : Option String :=
  if l.ft == ik then
    match l.args[1]? with
    | some (Join.Arg.val n) => some n
    | _ => none
  else none

def names (S : CSchema) (ik : String) :=
  (S.lv.flatMap fun r => r.legs.filterMap (fixed ik)).eraseDups

def edge (ik : String) (r : Join.JRule) : Join.JRule :=
  { r with legs := (r.legs.filter fun l => (fixed ik l).isNone).map fun l => {l with neg := false} }

def graph (S : CSchema) (ik : String) : CSchema :=
  { S with rules := S.lv.map (edge ik) }

def heads (S : CSchema) (ik : String) := chOf (graph S ik) ik

/-- Use the full, original producer and constraint read sets for every
selected head. All roots other than membership retain their original plan. -/
def limited (S : CSchema) (ik : String) (p : Repair) : Repair :=
  let hs := heads S ik
  let reads := (hs ++ impactReads S hs ++ (S.readLists.filter (touch hs)).flatten).eraseDups
  { p with
    impact := p.impact.map fun (k, prior) => (k, if k == ik then hs else prior)
    reads := p.reads.map fun (k, prior) => (k, if k == ik then reads else prior) }

def excludes (ik : String) (ns : List String) (f : Fact) : Prop :=
  f.1 = ik → ∀ n ∈ ns, f.2[1]? ≠ some n

theorem closed {S : CSchema} {ik : String} {r : Join.JRule} {l : Join.Leg}
    (hr : r ∈ S.lv) (hl : l ∈ r.legs) (h : l.ft ∈ heads S ik) :
    r.head ∈ heads S ik ∨ ∃ n ∈ names S ik, l.ft = ik ∧ l.args[1]? = some (.val n) := by
  cases e : fixed ik l with
  | some n =>
    right
    refine ⟨n, List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨r,hr,List.mem_filterMap.mpr ⟨l,hl,e⟩⟩), ?_⟩
    unfold fixed at e
    by_cases eq : l.ft = ik
    · cases a : l.args[1]? with
      | none => simp [eq,a] at e
      | some arg => cases arg <;> simp [eq,a] at e ⊢ <;> assumption
    · simp [eq] at e
  | none =>
    left
    have member : edge ik r ∈ (graph S ik).rules := List.mem_map.mpr ⟨r,hr,rfl⟩
    exact (chOf_ok (graph S ik) ik).2 (edge ik r) member ⟨{l with neg := false},
      List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [e]⟩,rfl⟩,rfl,h⟩

/-- For every producer omitted on a membership edge, the entire input
at the literal type, including for a denied leg, is unchanged. -/
theorem unchanged {S : CSchema} {ik : String} {r : Join.JRule} {l : Join.Leg}
    {P Q : List Fact} (hr : r ∈ S.lv) (hl : l ∈ r.legs)
    (touches : l.ft ∈ heads S ik) (skip : r.head ∉ heads S ik)
    (independent : ∀ f, ¬(f ∈ P ↔ f ∈ Q) → excludes ik (names S ik) f) :
    ∃ n, l.args[1]? = some (.val n) ∧ ∀ f : Fact,
      f.1 = l.ft → f.2[1]? = some n → (f ∈ P ↔ f ∈ Q) := by
  obtain ⟨n,hn,eq,arg⟩ := (closed hr hl touches).resolve_left skip
  refine ⟨n,arg,?_⟩
  intro f hf value
  exact Classical.byContradiction fun diff => independent f diff (hf.trans eq) n hn value

/-- Examine both signed sides, including all automatically filed supertypes.
Ill-shaped memberships take the ordinary validation path. -/
def relevant (ns : List String) : Form :=
  .cond (.comp (.prim "gt") (.pair (.prim "length") (.const (.n 2))))
    (.comp (.prim "member") (.pair (.sel 3) (.const (atoms ns)))) (.const T)

open Serve

/-- A membership changes a join only at the type values used by its
membership legs. Every other root still has the original check reads.
A denial of a subtype is just as much a dependency as a positive leg. -/
def checkKeys (ik : String) (q : Join.JRule) : Option (List String) :=
  (q.legs.filter (·.ft == ik)).mapM (fixed ik)

def checkTable (S : CSchema) (ik : String) : List (String × List String) :=
  S.tests.flatMap fun q => ((checkKeys ik q).getD []).map fun n => (n, joinReads q)

/-- The same type may activate several constraints. Keep all buckets,
including every alternative of a disjunctive participation check. -/
def checkReadsF (ik : String) (tbl : List (String × List String)) : Form :=
  let rows := tbl.map fun (n, ks) => Obj.q [.a n, atoms ks]
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let selected := Form.comp (.prim "theta:at_key") (.pair (.sel 3) (.const ix))
  .comp (.prim "concat") (.comp (.alpha (.sel 2))
    (.comp (.prim "concat") (.comp (.alpha selected) (typeF ik))))

/-- Roles to probe at each changed type. A present output is evidence
only for a stored head that rederiveF retains. The second component is
the complete literal suffix of that output, in primary role order. -/
structure Probes where
  absent : List (String × Nat) := []
  present : List (String × List String) := []
  mandatory : List (String × Nat) := []
  checks : List String := []

def Probes.roles (p : Probes) : List (String × Nat) :=
  let stored : List (String × Nat) := p.present.map fun r => (r.1, 1)
  (p.absent ++ p.mandatory ++ stored).eraseDups

private def atType (A : App) (v : Nat) (l : Join.Leg) : Option (String × Nat) := do
  guard (!l.neg && l.ft != A.ik && l.ft != A.cur && l.ft != A.passed)
  guard (!(ruleHeads A.S.lv).contains l.ft)
  let i ← l.args.idxOf? (.var v)
  let arity ← A.P.lookup l.ft
  guard (i < arity)
  return (l.ft, i + 1)

private def constantTail (A : App) (v : Nat) (r : Join.JRule) : Option (List String) := do
  guard (r.head != A.cur && r.head != A.passed)
  guard (A.P.lookup r.head == some r.out.length)
  guard (r.out.head? == some (.var v))
  r.out.tail.mapM fun a => match a with
    | .val s => some s
    | .var _ => none

/-- Failure to certify even one edge leaves the ordinary impact graph in
force. In particular, a negative leg cannot witness an empty positive
join, and neither a derived input nor an aggregate is a stored witness. -/
def probes (A : App) : Option Probes := do
  let ik := A.ik
  guard (A.P.lookup ik == some 2 && (cellScope A).bound.contains (ik, 1))
  guard (!A.S.aggs.any fun a => (joinReads a.stand).contains ik)
  let mut p : Probes := {}
  for r in A.S.rules do
    for l in r.legs do
      if l.ft == ik && (fixed ik l).isNone then
        guard (!l.neg)
        let some (Join.Arg.var v) := l.args[1]? | none
        if let some role := r.legs.findSome? (atType A v) then
          p := { p with absent := role :: p.absent }
        else
          let suffix ← constantTail A v r
          p := { p with present := (r.head, suffix) :: p.present }
  for m in A.repairSchema.mcs do
    let (ps, k, i) := m
    if (mcReads m).contains ik then
      if k != ik && ps.all (fun (f, j) => f != ik || j == 1) && (A.P.lookup k).any (i < ·) then
        p := { p with mandatory := (k, i + 1) :: p.mandatory }
      else p := { p with checks := mcReads m ++ p.checks }
  for q in A.S.tests do
    if (checkKeys ik q).isNone then p := { p with checks := joinReads q ++ p.checks }
  let other := (A.S.xucs.map joinReads ++ A.S.subs.map subReads).filter (·.contains ik)
  return {
    absent := p.absent.eraseDups, present := p.present.eraseDups
    mandatory := p.mandatory.eraseDups, checks := (ik :: p.checks ++ other.flatten).eraseDups }

/-- On the certified branch no head changes due to membership alone.
Do not discard the supports of a head reached through a different leg. -/
def isolated (ik : String) (p : Probes) (plan : Repair) : Repair :=
  { plan with
    impact := plan.impact.map fun (k, hs) => (k, if k == ik then [ik] else hs)
    reads := plan.reads.map fun (k, rs) => (k, if k == ik then p.checks else rs) }

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def missingF (want found : Form) := Form.comp diffF (.pair want found)

/-- Over ⟨db, add, drop, distinct type names, role replies⟩. A row of
another type cannot answer a required role. A stored conclusion must
match the entire tuple, never just its determinant. One of a fact type
with a default (follows) goes with what it rests on, so it is evidence
only where the change drops nothing. -/
def acceptedF (p : Probes) (follows : Bool := false) : Form :=
  let uncovered := p.mandatory.map fun (k,i) =>
    missingF (.sel 4) (.comp (.alpha (.sel (i+1))) (.comp (typeF k) (.sel 5)))
  let retained := p.present.map fun (k, suffix) =>
    let fact := listF ([.const (.a k), .prim "id"] ++ suffix.map fun s => .const (.a s))
    missingF (.comp (.alpha fact) (.sel 4)) (.sel 5)
  let blockers := p.absent.map fun (k,_) => Form.comp (typeF k) (.sel 5)
  op "null" (catF (blockers ++ uncovered ++ retained ++ if follows then [.sel 3] else []))

/-- Issue one indexed query per distinct (relation, position, type).
Neither a positive join nor mandatory coverage is inferred from a
machine list or a relationship compiled from an earlier population. -/
def probeF (p : Probes) : Form :=
  let roles := p.roles.map fun (k,i) => Obj.q [.a k, .n i]
  let pairs := op "concat" (.comp (.alpha (.prim "distl"))
    (op "distr" (.pair (.const (.q roles)) (.sel 4))))
  op "app:roles" (.pair (.sel 1) pairs)

private def guarded (A : App) (plan : Repair) (p : Probes) (fallback : Form) : Form :=
  let filed := Form.comp (fileF A.ik A.fl) (catF [.sel 2, .sel 3])
  let types := op "dedup" (.comp (.alpha (.sel 3)) (.comp (typeF A.ik) filed))
  let protectedKeys := p.roles.map Prod.fst
  let conflicting := plan.impact.filterMap fun (k,hs) =>
    if k != A.ik && touch protectedKeys hs then some k else none
  let skip := op "or" (.pair (anyOfF conflicting) (op "not" (op "null" (subjectsF A))))
  let localPlan := isolated A.ik p plan
  -- A check with its own indexed form reads nothing through the loader.
  let checks := checkReadsF A.ik (checkTable A.repairSchema A.ik)
  let evidence := catF ((p.mandatory.map Prod.fst).eraseDups.map fun k => .comp (typeF k) (.sel 5))
  -- dedup keeps the final occurrence. Preserve any already-loaded
  -- relation's original row order, including ordered aggregate inputs.
  let loaded := op "dedup" (catF [evidence, loadChangeF A localPlan (some checks)])
  let narrowed := changeF A localPlan (some loaded) (MachineReads.focused A localPlan)
  let decide := Form.cond (acceptedF p (p.present.any fun r => hasDefault A.dflts r.1)) narrowed fallback
  let ask := Form.comp decide (listF [.sel 1, .sel 2, .sel 3, .sel 4, probeF p])
  -- A value replacement often restores the exact same filings. The
  -- ordinary loader already verifies those against the live store.
  -- No need to query the type's declarations before that subject check.
  let filings := Form.comp (typeF A.ik) (fileF A.ik A.fl)
  let same := op "eq" (.pair (.comp filings (.sel 2)) (.comp filings (.sel 3)))
  let replace := Form.cond (op "null" (.sel 3)) (.const F) same
  .cond replace fallback
    (.cond (.comp skip filed) fallback (.comp ask (listF [.sel 1, .sel 2, .sel 3, types])))

private def withMachine (A : App) (plan : Repair) : Form :=
  changeF A plan none (MachineReads.focused A plan)

def change (A : App) (plan : Repair) : Form :=
  let general := withMachine A plan
  if A.ik.isEmpty || (ruleHeads A.S.lv).contains A.ik then general else
  let literals := names A.S A.ik
  let ordinary := if literals.isEmpty then general else withMachine A (limited A.repairSchema A.ik plan)
  let narrow := match probes A with
    | none => ordinary
    | some p => guarded A plan p ordinary
  let input := Form.comp (.prim "concat") (.pair (.sel 2) (.sel 3))
  let memberships := Form.comp (typeF A.ik) (.comp (fileF A.ik A.fl) input)
  let disjoint := Form.comp (.prim "null") (.comp (.filter (relevant literals)) memberships)
  .cond disjoint narrow general

/-- The indexed reader agrees on every role that names this player.
Rows for any other player, including other positions of this same
relation, need not be present. -/
def AtPlayer (ps : List (String × Nat)) (x : String) (P R : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ row : List String, row[p.2]? = some x → ((p.1, row) ∈ P ↔ (p.1, row) ∈ R)

private theorem sameViolation {P R : List Fact} {ps : List (String × Nat)} {k x : String} {j : Nat}
    (h : AtPlayer ((k, j) :: ps) x P R) :
    x ∈ mcSpec P ps k j ↔ x ∈ mcSpec R ps k j := by
  have role (p : String × Nat) (hp : p ∈ (k, j) :: ps) :
      JoinSlice.Witness P p.1 p.2 x ↔ JoinSlice.Witness R p.1 p.2 x := by
    constructor
    · rintro ⟨r, hr, pos⟩
      exact ⟨r, (h p hp r pos).mp hr, pos⟩
    · rintro ⟨r, hr, pos⟩
      exact ⟨r, (h p hp r pos).mpr hr, pos⟩
  rw [JoinSlice.violation, JoinSlice.violation]
  refine and_congr ?_ (not_congr (role (k, j) (List.mem_cons_self ..)))
  constructor
  · rintro ⟨p, hp, w⟩
    exact ⟨p, hp, (role p (List.mem_cons_of_mem _ hp)).mp w⟩
  · rintro ⟨p, hp, w⟩
    exact ⟨p, hp, (role p (List.mem_cons_of_mem _ hp)).mpr w⟩

/-- Candidates of mandatoryDeltaF. The revised slice can discharge a
player with positive evidence. An absent witness still needs a lookup. -/
def candidate (ps : List (String × Nat)) (k : String) (j : Nat)
    (added lost model : List Fact) (x : String) : Prop :=
  (JoinSlice.Plays added ps x ∨ JoinSlice.Witness lost k j x) ∧ ¬ JoinSlice.Witness model k j x

/-- Applying the same signed delta to the addressed replies gives exactly
the new offending players, including when the old store already had
violations or a player has several witnesses. -/
theorem indexedMandatory (ps : List (String × Nat)) (k : String) (j : Nat)
    (P Q added lost model R T : List Fact) (x : String)
    (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (sound : ∀ f ∈ model, f ∈ Q)
    (lookup : candidate ps k j added lost model x → AtPlayer ((k, j) :: ps) x P R) :
    (x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      candidate ps k j added lost model x ∧ x ∈ mcSpec T ps k j ∧ x ∉ mcSpec R ps k j := by
  have revised (h : candidate ps k j added lost model x) : AtPlayer ((k, j) :: ps) x Q T := by
    intro p hp row pos
    rw [delta, overlay, lookup h p hp row pos]
  constructor
  · intro fresh
    have selected : candidate ps k j added lost model x := by
      refine ⟨?_, ?_⟩
      · rcases JoinSlice.changed fresh with ⟨p,hp,r,now,old,pos⟩ | ⟨r,prior,gone,pos⟩
        · exact .inl ⟨p,hp,r,((delta _).mp now).resolve_left (fun h => old h.1),pos⟩
        · exact .inr ⟨r,Classical.byContradiction (fun kept =>
            gone ((delta _).mpr (.inl ⟨prior,kept⟩))),pos⟩
      · rintro ⟨r, hr, pos⟩
        exact ((JoinSlice.violation Q ps k j x).mp fresh.1).2 ⟨r, sound _ hr, pos⟩
    exact ⟨selected, (sameViolation (revised selected)).mp fresh.1,
      fun h => fresh.2 ((sameViolation (lookup selected)).mpr h)⟩
  · rintro ⟨selected, now, old⟩
    exact ⟨(sameViolation (revised selected)).mpr now,
      fun h => old ((sameViolation (lookup selected)).mp h)⟩

/-- The roles an instance's participation reads, each at the instance's position. -/
def participationRolesAt (ik : String) (cs : List (String × Nat × Nat)) : List (String × Nat) :=
  (ik, 0) :: cs.map fun c => (c.1, c.2.2)

private theorem sameParticipation {P R : List Fact} {ik noun : String} {cs : List (String × Nat × Nat)}
    {subs : List String} {x : String} (h : AtPlayer (participationRolesAt ik cs) x P R) :
    Unparticipating P ik noun cs subs x ↔ Unparticipating R ik noun cs subs x := by
  have filed (n : String) : (ik, [x, n]) ∈ P ↔ (ik, [x, n]) ∈ R :=
    h (ik, 0) List.mem_cons_self [x, n] rfl
  have role (c : String × Nat × Nat) (hc : c ∈ cs) (v : List String) (pos : v[c.2.2]? = some x) :
      (c.1, v) ∈ P ↔ (c.1, v) ∈ R :=
    h (c.1, c.2.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)) v pos
  constructor
  · rintro ⟨hn, hs, hc⟩
    exact ⟨(filed noun).mp hn, fun s hs' he => hs s hs' ((filed s).mpr he),
      fun c hc' v hv hl hp => hc c hc' v ((role c hc' v hp).mpr hv) hl hp⟩
  · rintro ⟨hn, hs, hc⟩
    exact ⟨(filed noun).mpr hn, fun s hs' he => hs s hs' ((filed s).mp he),
      fun c hc' v hv hl hp => hc c hc' v ((role c hc' v hp).mp hv) hl hp⟩

/-- Candidates of participationDeltaF: an instance newly filed under the
type, or one that lost a filing under a subtype or a fact of a role. -/
def participationCandidate (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (added lost : List Fact) (x : String) : Prop :=
  (ik, [x, noun]) ∈ added ∨ (∃ s ∈ subs, (ik, [x, s]) ∈ lost) ∨
    ∃ c ∈ cs, ∃ v, (c.1, v) ∈ lost ∧ v[c.2.2]? = some x

/-- Applying the same signed delta to the replies read by instance gives
exactly the instances that newly fail to participate, including where the
old store already failed or an instance has several witnesses. -/
theorem indexedParticipation (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (P Q added lost R T : List Fact) (x : String)
    (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (lookup : participationCandidate ik noun cs subs added lost x →
      AtPlayer (participationRolesAt ik cs) x P R) :
    (Unparticipating Q ik noun cs subs x ∧ ¬ Unparticipating P ik noun cs subs x) ↔
      participationCandidate ik noun cs subs added lost x ∧ Unparticipating T ik noun cs subs x ∧
        ¬ Unparticipating R ik noun cs subs x := by
  have revised (h : participationCandidate ik noun cs subs added lost x) :
      AtPlayer (participationRolesAt ik cs) x Q T := by
    intro p hp row pos
    rw [delta, overlay, lookup h p hp row pos]
  constructor
  · rintro ⟨now, old⟩
    have selected : participationCandidate ik noun cs subs added lost x := by
      obtain ⟨filedQ, noSub, noRole⟩ := now
      by_cases filedP : (ik, [x, noun]) ∈ P
      · refine .inr (Classical.byContradiction fun kept => old ⟨filedP, ?_, ?_⟩)
        · intro s hs he
          exact noSub s hs ((delta _).mpr (.inl ⟨he, fun gone => kept (.inl ⟨s, hs, gone⟩)⟩))
        · intro c hc v hv hl hp
          exact noRole c hc v ((delta _).mpr (.inl ⟨hv, fun gone => kept (.inr ⟨c, hc, v, gone, hp⟩)⟩)) hl hp
      · exact .inl (((delta _).mp filedQ).resolve_left fun h => filedP h.1)
    exact ⟨selected, (sameParticipation (revised selected)).mp now,
      fun h => old ((sameParticipation (lookup selected)).mpr h)⟩
  · rintro ⟨selected, now, old⟩
    exact ⟨(sameParticipation (revised selected)).mpr now,
      fun h => old ((sameParticipation (lookup selected)).mp h)⟩

structure Correct : Prop where
  mandatory : ∀ ps k j P Q added lost model R T x,
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f ∈ model, f ∈ Q) →
    (candidate ps k j added lost model x → AtPlayer ((k, j) :: ps) x P R) →
    ((x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      candidate ps k j added lost model x ∧ x ∈ mcSpec T ps k j ∧ x ∉ mcSpec R ps k j)
  participation : ∀ ik noun cs subs P Q added lost R T x,
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (participationCandidate ik noun cs subs added lost x → AtPlayer (participationRolesAt ik cs) x P R) →
    ((Unparticipating Q ik noun cs subs x ∧ ¬ Unparticipating P ik noun cs subs x) ↔
      participationCandidate ik noun cs subs added lost x ∧ Unparticipating T ik noun cs subs x ∧
        ¬ Unparticipating R ik noun cs subs x)
  reports : ∀ (P : List Fact) ik noun cs subs, (∀ c ∈ cs, c.2.2 < c.2.1) → ∀ x,
    (noun ++ " participates", [x]) ∈ Join.derive P (participationTest ik noun cs subs) ↔
      Unparticipating P ik noun cs subs x
  decoded : ∀ ik q noun cs subs, participationOf? ik q = some (noun, cs, subs) →
    q = participationTest ik noun cs subs ∧ ∀ c ∈ cs, c.2.2 < c.2.1
  slices : JoinSlice.Correct
  root : ∀ S ik, ik ∈ heads S ik
  preserved : ∀ S ik (r : Join.JRule) l (P Q : List Fact), r ∈ S.lv → l ∈ r.legs →
    l.ft ∈ heads S ik → r.head ∉ heads S ik →
    (∀ f, ¬(f ∈ P ↔ f ∈ Q) → excludes ik (names S ik) f) →
    ∃ n, l.args[1]? = some (.val n) ∧ ∀ f : Fact,
      f.1 = l.ft → f.2[1]? = some n → (f ∈ P ↔ f ∈ Q)
  emitted : ∀ ns ik x n, evF (relevant ns) (.q [.a ik, .a x, .a n]) =
      some (tv (ns.contains n))

theorem correct : Correct where
  mandatory := indexedMandatory
  participation := indexedParticipation
  reports := fun _ ik noun cs subs hcs x => participationTest_reports ik noun cs subs hcs x
  decoded := fun _ _ _ _ _ h => participationOf?_sound h
  slices := JoinSlice.correct
  root := fun S ik => (chOf_ok (graph S ik) ik).1
  preserved := fun _ _ _ _ _ _ => unchanged
  emitted := by
    intro ns ik x n
    exact member_atoms n ns

end Core.MembershipImpact

