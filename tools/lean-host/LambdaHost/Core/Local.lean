import LambdaHost.Core.KeyedRuns
import Std.Data.HashMap
import Std.Data.HashSet
/-
A WRITE IS CHECKED WHERE IT LANDS. create over a committed population P and an input I closes the entered facts of
P ++ I stratum by stratum and validates their stratified model; where no rule derives a fact type a rule denies, the
rules are one stratum and that model is the closure (stratSpec_fixed), and where P is the closure of its own entered
facts, as create commits it, and I holds no fact of a fact type a rule derives or denies, it is closing P ++ I
(close_entered). A store answers such a write by reading only the fact types the write can reach, and this module says
which those are and that reading them is enough, of rules in one stratum.

A write changes the fact types its input asserts and the heads of the rules that say one of them, and so on (Ch, closed
under the rules: ChClosed). A host reads the loaded fact types Rd: the changed ones, every leg of a rule that says a
changed one, and every fact type a constraint reads where it reads a changed one; and Rd is closed under the rules that
say a leg of it, which add their heads and denied legs to it (LocalHyp). Where P is closed under the rules (a round adds
nothing to it) and every rule says a leg:
  - the closure of P ++ I holds, of each fact type outside Ch, exactly P's facts (close_outside);
  - the closure of the loaded facts with the input, restrict Rd P ++ I, holds exactly the closure's facts of the loaded
    fact types and no other (close_local, local_close);
  - so the closure is P beside that local closure (close_same), the facts a write commits beyond P are the local
    closure's beyond the loaded facts, and validation splits along Ch (validSpec_local): each constraint that reads a
    changed fact type is decided over the local closure, and each other one is decided over P, which satisfies it
    where P validates.
So where P validates, create over P and I commits exactly where the local create commits (createL_local), and what it
commits is P and the local closure.

The split is per constraint (validOn: a predicate on the fact types a constraint reads picks the constraints it
decides). A constraint is decided only by the facts of the fact types it reads (validOn_congr), as validSpec_same says
of all of them at once.

Ch and Rd are compiled with the schema, an entry for each fact type it mentions (chTable, rdTable), and a write's are
its fact types and their entries (chU, rdU), which LocalHyp holds of (localHyp_of); a constraint is decided where the
input holds a fact of a fact type whose entry in Ch it reads (guardOf, touchSet), which is where it reads a changed fact
type (validOn_guard). So create_local states the whole result over the tables. As lambda, readsF answers the fact types
a write loads and createLV the local create, both proved under the mu (reads_mu, createL_mu); createL_store holds of any
loaded facts with the facts of P of those fact types, in any order; and LocalWrite, a conjunct of the root's run by AST,
puts them together.
-/
namespace Core
open Finiteness Mu Algebra

/-! ### Constraints decided over the fact types they read -/

/-- Two populations hold the same facts of each fact type among fs. -/
def SameOn (fs : List String) (A B : List Fact) : Prop := ∀ ft ∈ fs, ∀ v, (ft, v) ∈ A ↔ (ft, v) ∈ B

/-- The fact types a mandatory constraint reads: the one it constrains and each it covers. -/
def mcReads (m : List (String × Nat) × String × Nat) : List String := m.2.1 :: m.1.map (·.1)

/-- The fact types a join reads, said or denied. -/
def joinReads (q : Join.JRule) : List String := q.legs.map (·.ft)

/-- The fact types a join subset reads: those its two joins read. -/
def subReads (s : Join.JRule × Join.JRule) : List String := joinReads s.1 ++ joinReads s.2

/-- The fact types each constraint reads, constraint by constraint. -/
def CSchema.readLists (S : CSchema) : List (List String) :=
  S.ucs.map (fun u => [u.1]) ++ S.mcs.map mcReads ++ S.tests.map joinReads ++ S.xucs.map joinReads ++
    S.subs.map subReads

/-- Validation of the constraints whose read fact types g picks: the others hold whatever the population. -/
def validOn (S : CSchema) (g : List String → Bool) (P : List Fact) : Bool :=
  S.ucs.all (fun u => !g [u.1] || (ucSpec P u.1 u.2).isEmpty) &&
    S.mcs.all (fun m => !g (mcReads m) || (mcSpec P m.1 m.2.1 m.2.2).isEmpty) &&
      (S.tests.all fun q => !g (joinReads q) || (Join.derive (withLits S.lits P) q).isEmpty) &&
        (S.xucs.all fun x => !g (joinReads x) || (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty) &&
          S.subs.all fun s => !g (subReads s) || (subViol P s).isEmpty

theorem all_split {α : Type} (L : List α) (p f : α → Bool) :
    L.all f = ((L.all fun c => !p c || f c) && L.all fun c => !!p c || f c) := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, ih]
    cases p c <;> cases f c <;> simp

/-- Validation is the constraints g picks and the ones it does not. -/
theorem validSpec_split (S : CSchema) (g : List String → Bool) (P : List Fact) :
    validSpec S P = (validOn S g P && validOn S (fun fs => !g fs) P) := by
  simp only [validSpec, validOn]
  rw [all_split S.ucs (fun u => g [u.1]), all_split S.mcs (fun m => g (mcReads m)),
    all_split S.tests (fun q => g (joinReads q)), all_split S.xucs (fun x => g (joinReads x)),
    all_split S.subs (fun s => g (subReads s))]
  generalize (S.ucs.all fun c => !g [c.1] || (ucSpec P c.1 c.2).isEmpty) = a1
  generalize (S.ucs.all fun c => !!g [c.1] || (ucSpec P c.1 c.2).isEmpty) = a2
  generalize (S.mcs.all fun c => !g (mcReads c) || (mcSpec P c.1 c.2.1 c.2.2).isEmpty) = b1
  generalize (S.mcs.all fun c => !!g (mcReads c) || (mcSpec P c.1 c.2.1 c.2.2).isEmpty) = b2
  generalize (S.tests.all fun c => !g (joinReads c) || (Join.derive (withLits S.lits P) c).isEmpty) = c1
  generalize (S.tests.all fun c => !!g (joinReads c) || (Join.derive (withLits S.lits P) c).isEmpty) = c2
  generalize (S.xucs.all fun c => !g (joinReads c) || (ucSpec (Join.derive P c) c.head (xucKs c)).isEmpty) = d1
  generalize (S.xucs.all fun c => !!g (joinReads c) || (ucSpec (Join.derive P c) c.head (xucKs c)).isEmpty) = d2
  generalize (S.subs.all fun c => !g (subReads c) || (subViol P c).isEmpty) = e1
  generalize (S.subs.all fun c => !!g (subReads c) || (subViol P c).isEmpty) = e2
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> cases e1 <;>
    cases e2 <;> rfl

theorem uc_sameOn {A B : List Fact} {ft : String} (ks : List Nat) (h : SameOn [ft] A B) :
    (ucSpec A ft ks).isEmpty = (ucSpec B ft ks).isEmpty := by
  have hh : ∀ x, (ft, x) ∈ A ↔ (ft, x) ∈ B := h ft (by simp)
  apply Bool.eq_iff_iff.mpr
  rw [ucSpec_nil, ucSpec_nil]
  exact ⟨fun hA x hx y hy => hA x ((hh x).mpr hx) y ((hh y).mpr hy),
    fun hB x hx y hy => hB x ((hh x).mp hx) y ((hh y).mp hy)⟩

theorem mc_sameOn {A B : List Fact} (m : List (String × Nat) × String × Nat) (h : SameOn (mcReads m) A B) :
    (mcSpec A m.1 m.2.1 m.2.2).isEmpty = (mcSpec B m.1 m.2.1 m.2.2).isEmpty := by
  have hk : ∀ x, (m.2.1, x) ∈ A ↔ (m.2.1, x) ∈ B := h m.2.1 (by simp [mcReads])
  have hp : ∀ fp ∈ m.1, ∀ x, (fp.1, x) ∈ A ↔ (fp.1, x) ∈ B := fun fp hfp =>
    h fp.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hfp))
  apply Bool.eq_iff_iff.mpr
  rw [mcSpec_nil, mcSpec_nil]
  constructor
  · intro hA fp hfp r hr x hx
    obtain ⟨w, hw, hwx⟩ := hA fp hfp r ((hp fp hfp r).mpr hr) x hx
    exact ⟨w, (hk w).mp hw, hwx⟩
  · intro hB fp hfp r hr x hx
    obtain ⟨w, hw, hwx⟩ := hB fp hfp r ((hp fp hfp r).mp hr) x hx
    exact ⟨w, (hk w).mpr hw, hwx⟩

/-- A join derives the same facts from two populations that hold the same facts of each fact type it reads. -/
theorem derive_sameOn {A B : List Fact} (q : Join.JRule) (h : SameOn (joinReads q) A B) :
    Same (Join.derive A q) (Join.derive B q) := by
  have hl : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ A ↔ (l.ft, v) ∈ B := fun l hl => h l.ft (List.mem_map_of_mem hl)
  have h2 := Join.derive_on hl
  exact fun x => ⟨fun hx => h2.1 x hx, fun hx => h2.2 x hx⟩

theorem isEmpty_same {A B : List Fact} (h : Same A B) : A.isEmpty = B.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  exact ⟨fun hA x hx => hA x ((h x).mpr hx), fun hB x hx => hB x ((h x).mp hx)⟩

theorem test_sameOn {A B : List Fact} (L : List Fact) (q : Join.JRule) (h : SameOn (joinReads q) A B) :
    (Join.derive (withLits L A) q).isEmpty = (Join.derive (withLits L B) q).isEmpty := by
  apply isEmpty_same
  apply derive_sameOn
  intro ft hft v
  simp only [mem_withLits, h ft hft v]

theorem xuc_sameOn {A B : List Fact} (x : Join.JRule) (h : SameOn (joinReads x) A B) :
    (ucSpec (Join.derive A x) x.head (xucKs x)).isEmpty = (ucSpec (Join.derive B x) x.head (xucKs x)).isEmpty :=
  uc_sameOn _ fun ft hft v => by
    simp only [List.mem_singleton] at hft
    subst hft
    exact derive_sameOn x h (x.head, v)

theorem sub_sameOn {A B : List Fact} (s : Join.JRule × Join.JRule) (h : SameOn (subReads s) A B) :
    (subViol A s).isEmpty = (subViol B s).isEmpty := by
  have h1 := derive_sameOn s.1 fun ft hft => h ft (List.mem_append_left _ hft)
  have h2 := derive_sameOn s.2 fun ft hft => h ft (List.mem_append_right _ hft)
  apply isEmpty_same
  intro f
  rw [mem_subViol, mem_subViol, h1 f, h2 f]

theorem all_congr' {α : Type} {L : List α} {f g : α → Bool} (h : ∀ x ∈ L, f x = g x) : L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, h c (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The constraints g picks are decided alike over two populations that hold the same facts of each fact type such a
constraint reads. -/
theorem validOn_congr (S : CSchema) (g : List String → Bool) {A B : List Fact}
    (h : ∀ fs ∈ S.readLists, g fs = true → SameOn fs A B) : validOn S g A = validOn S g B := by
  have hu : ∀ u ∈ S.ucs, g [u.1] = true → SameOn [u.1] A B := fun u hu =>
    h _ (by
      simp only [CSchema.readLists, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))))
  have hm : ∀ m ∈ S.mcs, g (mcReads m) = true → SameOn (mcReads m) A B := fun m hm =>
    h _ (by
      simp only [CSchema.readLists, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))))
  have ht : ∀ q ∈ S.tests, g (joinReads q) = true → SameOn (joinReads q) A B := fun q hq =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩)))
  have hx : ∀ x ∈ S.xucs, g (joinReads x) = true → SameOn (joinReads x) A B := fun x hx =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have hs : ∀ s ∈ S.subs, g (subReads s) = true → SameOn (subReads s) A B := fun s hs =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩)
  have e1 : (S.ucs.all fun u => !g [u.1] || (ucSpec A u.1 u.2).isEmpty) =
      S.ucs.all fun u => !g [u.1] || (ucSpec B u.1 u.2).isEmpty := by
    apply all_congr'
    intro u hu'
    cases hg : g [u.1]
    · rfl
    · simp only [Bool.not_true, Bool.false_or, uc_sameOn u.2 (hu u hu' hg)]
  have e2 : (S.mcs.all fun m => !g (mcReads m) || (mcSpec A m.1 m.2.1 m.2.2).isEmpty) =
      S.mcs.all fun m => !g (mcReads m) || (mcSpec B m.1 m.2.1 m.2.2).isEmpty := by
    apply all_congr'
    intro m hm'
    cases hg : g (mcReads m)
    · rfl
    · simp only [Bool.not_true, Bool.false_or, mc_sameOn m (hm m hm' hg)]
  have e3 : (S.tests.all fun q => !g (joinReads q) || (Join.derive (withLits S.lits A) q).isEmpty) =
      S.tests.all fun q => !g (joinReads q) || (Join.derive (withLits S.lits B) q).isEmpty := by
    apply all_congr'
    intro q hq
    cases hg : g (joinReads q)
    · rfl
    · simp only [Bool.not_true, Bool.false_or, test_sameOn S.lits q (ht q hq hg)]
  have e4 : (S.xucs.all fun x => !g (joinReads x) || (ucSpec (Join.derive A x) x.head (xucKs x)).isEmpty) =
      S.xucs.all fun x => !g (joinReads x) || (ucSpec (Join.derive B x) x.head (xucKs x)).isEmpty := by
    apply all_congr'
    intro x hx'
    cases hg : g (joinReads x)
    · rfl
    · simp only [Bool.not_true, Bool.false_or, xuc_sameOn x (hx x hx' hg)]
  have e5 : (S.subs.all fun s => !g (subReads s) || (subViol A s).isEmpty) =
      S.subs.all fun s => !g (subReads s) || (subViol B s).isEmpty := by
    apply all_congr'
    intro s hs'
    cases hg : g (subReads s)
    · rfl
    · simp only [Bool.not_true, Bool.false_or, sub_sameOn s (hs s hs' hg)]
  simp only [validOn, e1, e2, e3, e4, e5]

/-! ### What a write reaches -/

/-- Whether some fact type among fs is in Ch. -/
def touch (Ch : List String) (fs : List String) : Bool := fs.any fun f => Ch.contains f

/-- Some leg r says is of a fact type among fs. -/
def SaysIn (fs : List String) (r : Join.JRule) : Prop := ∃ l ∈ r.legs, l.neg = false ∧ l.ft ∈ fs

/-- The facts of a population whose fact types are among fs. -/
def restrict (fs : List String) (P : List Fact) : List Fact := P.filter fun f => decide (f.1 ∈ fs)

theorem mem_restrict {fs : List String} {P : List Fact} {x : Fact} : x ∈ restrict fs P ↔ x ∈ P ∧ x.1 ∈ fs := by
  simp [restrict]

/-- What a local create supposes: the rules derive no fact type a rule denies, and each says a leg;
P is closed under them; the input asserts only changed fact types; the changed fact types hold each head of a rule that
says one of them; the loaded ones hold the changed ones, each leg of a rule that says a changed one, and each fact type
a constraint reads where it reads a changed one; and a rule that says a loaded one has its head and denied legs loaded.
-/
structure LocalHyp (S : CSchema) (Ch Rd : List String) (P I : List Fact) : Prop where
  fixed : Join.DeniedFixed S.rules
  said : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false
  closed : Sub (stepSpec S.rules P) P
  input : ∀ f ∈ I, f.1 ∈ Ch
  chClosed : ∀ r ∈ S.rules, SaysIn Ch r → r.head ∈ Ch
  chRd : ∀ f ∈ Ch, f ∈ Rd
  legsRd : ∀ r ∈ S.rules, SaysIn Ch r → ∀ l ∈ r.legs, l.ft ∈ Rd
  readsRd : ∀ fs ∈ S.readLists, touch Ch fs = true → ∀ f ∈ fs, f ∈ Rd
  rdClosed : ∀ r ∈ S.rules, SaysIn Rd r → r.head ∈ Rd ∧ ∀ l ∈ r.legs, l.neg = true → l.ft ∈ Rd

theorem sub_step_iff {R : List Join.JRule} {Q : List Fact} :
    Sub (stepSpec R Q) Q ↔ ∀ r ∈ R, Sub (Join.derive Q r) Q := by
  constructor
  · intro h r hr x hx
    exact h x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hx⟩))
  · intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
      exact h r hr x hx

theorem step_nil (P : List Fact) (l : Join.Leg) : Join.step P [] l = [] := by
  cases hn : l.neg <;> simp [Join.step, hn]

theorem foldl_step_nil (P : List Fact) : ∀ legs : List Join.Leg, legs.foldl (Join.step P) [] = []
  | [] => rfl
  | l :: ls => by simp only [List.foldl_cons, step_nil, foldl_step_nil P ls]

/-- A join one of whose said legs reads a fact type the population holds no fact of derives nothing. -/
theorem derive_nil_of_said {Q : List Fact} {r : Join.JRule} {l0 : Join.Leg} (hl : l0 ∈ r.legs)
    (hn : l0.neg = false) (he : ∀ v, (l0.ft, v) ∉ Q) : Join.derive Q r = [] := by
  have hstep : ∀ E, Join.step Q E l0 = [] := by
    intro E
    have ho : ofType Q l0.ft = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => he v (mem_ofType.mp hv)
    simp [Join.step, hn, ho]
  have hf : ∀ (legs : List Join.Leg) (E : List Join.Env), l0 ∈ legs → legs.foldl (Join.step Q) E = [] := by
    intro legs
    induction legs with
    | nil => intro _ h; cases h
    | cons l ls ih =>
      intro E h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · rw [hstep, foldl_step_nil]
      · exact ih _ h
  simp [Join.derive, Join.envsOf, hf r.legs [[]] hl]

/-! ### The closure, outside and inside what a write reaches -/

section reach
variable {S : CSchema} {Ch Rd : List String} {P I : List Fact} (H : LocalHyp S Ch Rd P I)
include H

theorem derive_closed : ∀ r ∈ S.rules, Sub (Join.derive P r) P := sub_step_iff.mp H.closed

/-- The closure of P ++ I holds, of each fact type a write does not change, exactly P's facts. -/
theorem close_outside : ∀ x ∈ closeSpec S.rules (P ++ I), x.1 ∉ Ch → x ∈ P := by
  have hl := close_least S.rules (P ++ I)
  have hden := hl.2.2.2 H.fixed
  let Q := P ++ (closeSpec S.rules (P ++ I)).filter fun f => decide (f.1 ∈ Ch)
  have hQC : Sub Q (closeSpec S.rules (P ++ I)) := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hl.1 x (List.mem_append_left _ hx)
    · exact (List.mem_filter.mp hx).1
  have hIQ : ∀ x ∈ P ++ I, x ∈ Q := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl.1 x (List.mem_append_right _ hx), by simp [H.input x hx]⟩)
  have hsub : Sub (closeSpec S.rules (P ++ I)) Q := by
    apply hl.2.2.1 Q (fun x hx => hIQ x hx)
    · intro r hr l hlm hn v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ hv
      · exact hden r hr l hlm hn v (List.mem_filter.mp hv).1
    · apply sub_step_iff.mpr
      intro r hr
      by_cases hs : SaysIn Ch r
      · have hhd := H.chClosed r hr hs
        intro x hx
        have hxC : x ∈ Join.derive (closeSpec S.rules (P ++ I)) r :=
          Join.derive_mono_on (fun l _ _ v hv => hQC _ hv) (fun l hlm hn v hv => hIQ _ (hden r hr l hlm hn v hv)) x hx
        have hx1 : x.1 = r.head := (derive_shape hx).1
        exact List.mem_append_right _ (List.mem_filter.mpr
          ⟨sub_step_iff.mp hl.2.1 r hr x hxC, by simp [hx1, hhd]⟩)
      · intro x hx
        have hxP : x ∈ Join.derive P r := by
          refine Join.derive_mono_on (fun l hlm hn v hv => ?_) (fun l _ _ v hv => List.mem_append_left _ hv) x hx
          rcases List.mem_append.mp hv with hv | hv
          · exact hv
          · exact absurd ⟨l, hlm, hn, by simpa using (List.mem_filter.mp hv).2⟩ hs
        exact List.mem_append_left _ (derive_closed H r hr x hxP)
  intro x hx hxc
  rcases List.mem_append.mp (hsub x hx) with h | h
  · exact h
  · exact absurd (by simpa using (List.mem_filter.mp h).2) hxc

/-- The local closure holds only the closure's facts of the loaded fact types. -/
theorem close_local : ∀ x ∈ closeSpec S.rules (restrict Rd P ++ I),
    x ∈ closeSpec S.rules (P ++ I) ∧ x.1 ∈ Rd := by
  have hl := close_least S.rules (P ++ I)
  have hden := hl.2.2.2 H.fixed
  have hl' := close_least S.rules (restrict Rd P ++ I)
  let Q := (closeSpec S.rules (P ++ I)).filter fun f => decide (f.1 ∈ Rd)
  have hsub : Sub (closeSpec S.rules (restrict Rd P ++ I)) Q := by
    apply hl'.2.2.1 Q
    · intro x hx
      apply List.mem_filter.mpr
      rcases List.mem_append.mp hx with hx | hx
      · have hx' := mem_restrict.mp hx
        exact ⟨hl.1 x (List.mem_append_left _ hx'.1), by simp [hx'.2]⟩
      · exact ⟨hl.1 x (List.mem_append_right _ hx), by simp [H.chRd _ (H.input x hx)]⟩
    · intro r hr l hlm hn v hv
      have hv' := List.mem_filter.mp hv
      rcases List.mem_append.mp (hden r hr l hlm hn v hv'.1) with h | h
      · exact List.mem_append_left _ (mem_restrict.mpr ⟨h, by simpa using hv'.2⟩)
      · exact List.mem_append_right _ h
    · apply sub_step_iff.mpr
      intro r hr
      by_cases hs : SaysIn Rd r
      · obtain ⟨hhd, hdn⟩ := H.rdClosed r hr hs
        intro x hx
        have hxC : x ∈ Join.derive (closeSpec S.rules (P ++ I)) r :=
          Join.derive_mono_on (fun l _ _ v hv => (List.mem_filter.mp hv).1)
            (fun l hlm hn v hv => List.mem_filter.mpr ⟨hv, by simp [hdn l hlm hn]⟩) x hx
        have hx1 : x.1 = r.head := (derive_shape hx).1
        exact List.mem_filter.mpr ⟨sub_step_iff.mp hl.2.1 r hr x hxC, by simp [hx1, hhd]⟩
      · obtain ⟨l0, hl0, hn0⟩ := H.said r hr
        have he : ∀ v, (l0.ft, v) ∉ Q := fun v hv =>
          hs ⟨l0, hl0, hn0, by simpa using (List.mem_filter.mp hv).2⟩
        rw [derive_nil_of_said hl0 hn0 he]
        intro _ h; cases h
  intro x hx
  have h := List.mem_filter.mp (hsub x hx)
  exact ⟨h.1, by simpa using h.2⟩

/-- The closure's facts of the loaded fact types are the local closure's. -/
theorem local_close : ∀ x ∈ closeSpec S.rules (P ++ I), x.1 ∈ Rd → x ∈ closeSpec S.rules (restrict Rd P ++ I) := by
  have hl := close_least S.rules (P ++ I)
  have hl' := close_least S.rules (restrict Rd P ++ I)
  have hden' := hl'.2.2.2 H.fixed
  let C' := closeSpec S.rules (restrict Rd P ++ I)
  have hPC' : ∀ x ∈ P, x.1 ∈ Rd → x ∈ C' := fun x hx hr =>
    hl'.1 x (List.mem_append_left _ (mem_restrict.mpr ⟨hx, hr⟩))
  let Q := C' ++ P
  have hsub : Sub (closeSpec S.rules (P ++ I)) Q := by
    apply hl.2.2.1 Q
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ (hl'.1 x (List.mem_append_right _ hx))
    · intro r hr l hlm hn v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp (hden' r hr l hlm hn v hv) with h | h
        · exact List.mem_append_left _ (mem_restrict.mp h).1
        · exact List.mem_append_right _ h
      · exact List.mem_append_left _ hv
    · apply sub_step_iff.mpr
      intro r hr
      by_cases hs : SaysIn Ch r
      · have hlegs := H.legsRd r hr hs
        intro x hx
        have hxC' : x ∈ Join.derive C' r := by
          refine Join.derive_mono_on (fun l hlm _ v hv => ?_) (fun l _ _ v hv => List.mem_append_left _ hv) x hx
          rcases List.mem_append.mp hv with hv | hv
          · exact hv
          · exact hPC' _ hv (hlegs l hlm)
        exact List.mem_append_left _ (sub_step_iff.mp hl'.2.1 r hr x hxC')
      · intro x hx
        have hxP : x ∈ Join.derive P r := by
          refine Join.derive_mono_on (fun l hlm hn v hv => ?_) (fun l _ _ v hv => List.mem_append_right _ hv) x hx
          rcases List.mem_append.mp hv with hv | hv
          · have hc := close_local H _ hv
            exact close_outside H _ hc.1 fun hch => hs ⟨l, hlm, hn, hch⟩
          · exact hv
        exact List.mem_append_right _ (derive_closed H r hr x hxP)
  intro x hx hxr
  rcases List.mem_append.mp (hsub x hx) with h | h
  · exact h
  · exact hPC' x h hxr

/-- The closure of P ++ I is P beside the local closure. -/
theorem close_same : Same (closeSpec S.rules (P ++ I)) (P ++ closeSpec S.rules (restrict Rd P ++ I)) := by
  have hl := close_least S.rules (P ++ I)
  intro x
  constructor
  · intro hx
    by_cases hc : x.1 ∈ Ch
    · exact List.mem_append_right _ (local_close H x hx (H.chRd _ hc))
    · exact List.mem_append_left _ (close_outside H x hx hc)
  · intro hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl.1 x (List.mem_append_left _ hx)
    · exact (close_local H x hx).1

/-- Validation of the closure is the local validation of the local closure and, of each constraint that reads no
changed fact type, its validation over P. -/
theorem validSpec_local :
    validSpec S (closeSpec S.rules (P ++ I)) =
      (validOn S (touch Ch) (closeSpec S.rules (restrict Rd P ++ I)) && validOn S (fun fs => !touch Ch fs) P) := by
  have hl := close_least S.rules (P ++ I)
  rw [validSpec_split S (touch Ch)]
  congr 1
  · apply validOn_congr
    intro fs hfs hg ft hft v
    have hrd := H.readsRd fs hfs hg ft hft
    exact ⟨fun h => local_close H _ h hrd, fun h => (close_local H _ h).1⟩
  · apply validOn_congr
    intro fs hfs hg ft hft v
    have hnc : ft ∉ Ch := fun hc => by
      simp only [touch, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hg
      exact hg ft hft hc
    exact ⟨fun h => close_outside H _ h hnc, fun h => hl.1 _ (List.mem_append_left _ h)⟩

end reach

/-! ### The local create -/

/-- Where P validates, create over P and I commits exactly where the local create over the loaded facts commits, and
what it commits is P beside what the local create commits. -/
theorem createL_local {S : CSchema} {Ch Rd : List String} {P I : List Fact} (H : LocalHyp S Ch Rd P I)
    (hP : validSpec S P = true) :
    validSpec S (closeSpec S.rules (P ++ I)) = validOn S (touch Ch) (closeSpec S.rules (restrict Rd P ++ I)) ∧
      Same (closeSpec S.rules (P ++ I)) (P ++ closeSpec S.rules (restrict Rd P ++ I)) := by
  have hfar : validOn S (fun fs => !touch Ch fs) P = true := by
    rw [validSpec_split S (touch Ch)] at hP
    simp only [Bool.and_eq_true] at hP
    exact hP.2
  exact ⟨by rw [validSpec_local H, hfar, Bool.and_true], close_same H⟩

/-! ### What a write reaches, computed per fact type

Ch and Rd are computed when the schema is compiled, once for each fact type the schema mentions (allFTs): chOf grows a
fact type by the heads of the rules that say a leg of what it holds, for up to as many rounds as there are rules,
stopping at the first round that adds nothing, and keeps the result where it is closed under the rules (chClosedIx),
else every head; rdOf grows the loaded fact types likewise, for up to as many rounds as there are fact types, and keeps
the result where it is what LocalHyp asks (rdOKB), else every fact type the schema mentions. Either way each is
what LocalHyp asks of it (chOf_ok, rdOf_ok), so the check decides only how much a write reads, never whether what it
reads is enough. A write's Ch and Rd are its fact types and their entries (chU, rdU), which LocalHyp holds of
(localHyp_of). -/

/-- The fact types a schema mentions: each rule's head and legs, and each fact type a constraint reads. -/
def CSchema.allFTs (S : CSchema) : List String :=
  ((S.rules.flatMap fun r => r.head :: joinReads r) ++ S.readLists.flatten).eraseDups

/-- The members of xs, each at its first place, in one pass asking a hash set of those kept (eraseDupsH_eq). -/
def eraseDupsH {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (fun (acc : Std.HashSet α × Array α) x =>
    if acc.1.contains x then acc else (acc.1.insert x, acc.2.push x)) ({}, #[])).2.toList

theorem eraseDupsH_loop {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) (acc : Std.HashSet α × Array α)
    (hacc : ∀ y, acc.1.contains y = true ↔ y ∈ acc.2.toList) :
    (xs.foldl (fun (acc : Std.HashSet α × Array α) x =>
      if acc.1.contains x then acc else (acc.1.insert x, acc.2.push x)) acc).2.toList =
      List.eraseDupsBy.loop (· == ·) xs acc.2.toList.reverse := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    have hany : (acc.2.toList.reverse.any fun b => x == b) = acc.1.contains x := by
      apply Bool.eq_iff_iff.mpr
      rw [hacc x, List.any_eq_true]
      simp only [List.mem_reverse, beq_iff_eq]
      exact ⟨fun ⟨b, hb, e⟩ => by subst e; exact hb, fun h => ⟨x, h, rfl⟩⟩
    simp only [List.foldl_cons, List.eraseDupsBy.loop, hany]
    cases hx : acc.1.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      · simp [Array.toList_push, List.reverse_append]
      · intro y
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hacc y, Array.toList_push,
          List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim (fun e => Or.inr e.symm) Or.inl, fun h => h.elim Or.inr (fun e => Or.inl e.symm)⟩
    · simp only [↓reduceIte]
      exact ih acc hacc

theorem eraseDupsH_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) : eraseDupsH xs = xs.eraseDups := by
  simp only [eraseDupsH, List.eraseDups, List.eraseDupsBy]
  rw [eraseDupsH_loop xs ({}, #[]) (by simp)]
  rfl

/-- CSchema.allFTs as the compiler runs it (`@[csimp]`): its repeats erased in one pass (eraseDupsH_eq). -/
def CSchema.allFTsFast (S : CSchema) : List String :=
  eraseDupsH ((S.rules.flatMap fun r => r.head :: joinReads r) ++ S.readLists.flatten)

@[csimp] theorem allFTs_eq_allFTsFast : @CSchema.allFTs = @CSchema.allFTsFast := by
  funext S
  simp only [CSchema.allFTs, CSchema.allFTsFast, eraseDupsH_eq]

theorem head_allFTs {S : CSchema} {r : Join.JRule} (hr : r ∈ S.rules) : r.head ∈ S.allFTs := by
  simp only [CSchema.allFTs, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons]
  exact Or.inl ⟨r, hr, Or.inl rfl⟩

theorem leg_allFTs {S : CSchema} {r : Join.JRule} (hr : r ∈ S.rules) {l : Join.Leg} (hl : l ∈ r.legs) :
    l.ft ∈ S.allFTs := by
  simp only [CSchema.allFTs, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons]
  exact Or.inl ⟨r, hr, Or.inr (List.mem_map_of_mem hl)⟩

theorem read_allFTs {S : CSchema} {fs : List String} (hfs : fs ∈ S.readLists) {f : String} (hf : f ∈ fs) :
    f ∈ S.allFTs := by
  simp only [CSchema.allFTs, List.mem_eraseDups, List.mem_append, List.mem_flatten]
  exact Or.inr ⟨fs, hfs, hf⟩

/-- SaysIn, decided. -/
def saysInB (fs : List String) (r : Join.JRule) : Bool := r.legs.any fun l => !l.neg && fs.contains l.ft

theorem saysInB_iff {fs : List String} {r : Join.JRule} : saysInB fs r = true ↔ SaysIn fs r := by
  simp [saysInB, SaysIn, List.any_eq_true]

theorem touch_iff {Ch fs : List String} : touch Ch fs = true ↔ ∃ f ∈ fs, f ∈ Ch := by
  simp [touch, List.any_eq_true]

/-- Ch is closed under the rules: each rule that says a leg of it has its head in it. -/
def ChClosed (S : CSchema) (c : List String) : Prop := ∀ r ∈ S.rules, SaysIn c r → r.head ∈ c

/-- What LocalHyp asks of the loaded fact types d for the changed ones c. -/
def RdOK (S : CSchema) (c d : List String) : Prop :=
  (∀ f ∈ c, f ∈ d) ∧ (∀ r ∈ S.rules, SaysIn c r → ∀ l ∈ r.legs, l.ft ∈ d) ∧
    (∀ fs ∈ S.readLists, touch c fs = true → ∀ f ∈ fs, f ∈ d) ∧
      ∀ r ∈ S.rules, SaysIn d r → r.head ∈ d ∧ ∀ l ∈ r.legs, l.neg = true → l.ft ∈ d

/-! The rules each fact type says, by position, are formed once for a table: a round of a closure reads only the rules
the fact types it last added say, since a rule an older one says gave its fact types in an earlier round. The result is
kept where the check of what LocalHyp asks of it holds: closure asked through the index (chClosedIx, sound by
mem_posIndex), and what a write loads asked of hash sets of its lists (rdOKH), which answer as the list check does
(rdOKH_eq). -/

/-- For each key keys gives an item of xs, the positions of the items it gives it for, ascending. -/
def posIndex {α : Type} (keys : α → List String) (xs : List α) : Std.HashMap String (Array Nat) :=
  xs.zipIdx.foldl (fun m p => (keys p.1).eraseDups.foldl (fun m f => m.insert f ((m.getD f #[]).push p.2)) m) {}

theorem mem_posIndex_push (ks : List String) (i : Nat) (m : Std.HashMap String (Array Nat)) (f : String) (j : Nat) :
    j ∈ ((ks.foldl (fun m g => m.insert g ((m.getD g #[]).push i)) m).getD f #[]).toList ↔
      j ∈ (m.getD f #[]).toList ∨ (f ∈ ks ∧ j = i) := by
  induction ks generalizing m with
  | nil => simp
  | cons g ks ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases hg : g = f
    · subst hg
      simp only [beq_self_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, true_or, true_and]
      constructor
      · rintro ((h | h) | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
    · have hb : (g == f) = false := by simpa using hg
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2⟩
      · rintro (h | ⟨h1 | h1, h2⟩)
        · exact Or.inl h
        · exact absurd h1.symm hg
        · exact Or.inr ⟨h1, h2⟩

/-- The index lists a position under a key exactly where the item there gives that key. -/
theorem mem_posIndex {α : Type} (keys : α → List String) (xs : List α) (f : String) (j : Nat) :
    j ∈ ((posIndex keys xs).getD f #[]).toList ↔ ∃ x, xs[j]? = some x ∧ f ∈ keys x := by
  have step : ∀ (L : List (α × Nat)) (m : Std.HashMap String (Array Nat)),
      j ∈ ((L.foldl (fun m p => (keys p.1).eraseDups.foldl (fun m f => m.insert f ((m.getD f #[]).push p.2)) m)
        m).getD f #[]).toList ↔ j ∈ (m.getD f #[]).toList ∨ ∃ p ∈ L, p.2 = j ∧ f ∈ keys p.1 := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons p L ih =>
      intro m
      rw [List.foldl_cons, ih, mem_posIndex_push, List.mem_eraseDups]
      constructor
      · rintro ((h | ⟨hf, rfl⟩) | ⟨q, hq, hj, hf⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_self .., rfl, hf⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hj, hf⟩
      · rintro (h | ⟨q, hq, hj, hf⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl (Or.inr ⟨hf, hj.symm⟩)
          · exact Or.inr ⟨q, hq, hj, hf⟩
  rw [posIndex, step]
  simp only [Std.HashMap.getD_empty, Array.toList_empty, List.not_mem_nil, false_or]
  constructor
  · rintro ⟨p, hp, rfl, hf⟩
    exact ⟨p.1, List.mem_zipIdx_iff_getElem?.mp hp, hf⟩
  · rintro ⟨x, hx, hf⟩
    exact ⟨(x, j), List.mem_zipIdx_iff_getElem?.mpr hx, rfl, hf⟩

/-- The fact types a rule says: its legs not denied. -/
def saidFTs (r : Join.JRule) : List String := (r.legs.filter fun l => !l.neg).map (·.ft)

/-- For each fact type a rule says, the positions of the rules that say it, ascending. -/
def saidIndex (rs : Array Join.JRule) : Std.HashMap String (Array Nat) := posIndex saidFTs rs.toList

/-- For each fact type a read list reads, the positions of the read lists that read it, ascending. -/
def readIndex (ra : Array (List String)) : Std.HashMap String (Array Nat) := posIndex id ra.toList

/-- A sorted list with each run kept once. -/
def dedupSorted : List Nat → List Nat
  | a :: b :: t => if a == b then dedupSorted (b :: t) else a :: dedupSorted (b :: t)
  | l => l

/-- The positions an index keeps for any of xs, ascending. -/
def indexed (ix : Std.HashMap String (Array Nat)) (xs : List String) : List Nat :=
  dedupSorted ((xs.flatMap fun x => (ix.getD x #[]).toList).mergeSort fun a b => decide (a ≤ b))

/-- The first of each of xs not seen, in order. -/
def firstNew (seen : Std.HashSet String) : List String → List String
  | [] => []
  | x :: t => if seen.contains x then firstNew seen t else x :: firstNew (seen.insert x) t

/-- Up to k rounds of a closure, stopping at the first that adds nothing: each round adds the fact types out gives for
the rules the newest fact types say, in the order of the rules, that d does not hold. -/
def closeRounds (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (out : Join.JRule → List String) :
    Nat → Std.HashSet String → Array String → List String → Array String
  | 0, _, d, _ => d
  | k + 1, seen, d, newest =>
    match firstNew seen ((indexed ix newest).flatMap fun i => (rs[i]?.map out).getD []) with
    | [] => d
    | more => closeRounds rs ix out k (more.foldl (·.insert ·) seen) (d ++ more.toArray) more

/-- saysInB, asking a hash set. -/
def saysInH (h : Std.HashSet String) (r : Join.JRule) : Bool := r.legs.any fun l => !l.neg && h.contains l.ft

theorem saysInH_ofList (c : List String) (r : Join.JRule) : saysInH (Std.HashSet.ofList c) r = saysInB c r := by
  simp only [saysInH, saysInB, Std.HashSet.contains_ofList]

/-- Whether c is closed under the rules by position rs, asked through their index ix: each rule the index lists under a
fact type of c has its head in c. -/
def chClosedIx (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (c : List String) : Bool :=
  let h := Std.HashSet.ofList c
  c.all fun f => (ix.getD f #[]).toList.all fun i => (rs[i]?.map fun r => h.contains r.head).getD true

/-- Over the schema's own rules and index, the check holds only of what is closed: a rule that says a leg of c is
listed under that leg's fact type (mem_posIndex). -/
theorem chClosedIx_sound {S : CSchema} {c : List String}
    (h : chClosedIx S.rules.toArray (saidIndex S.rules.toArray) c = true) : ChClosed S c := by
  intro r hr hs
  obtain ⟨l, hl, hn, hc⟩ := hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hix : i ∈ ((saidIndex S.rules.toArray).getD l.ft #[]).toList := by
    rw [saidIndex, mem_posIndex]
    exact ⟨r, by simpa using hi, List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hn]⟩, rfl⟩⟩
  simp only [chClosedIx, List.all_eq_true] at h
  have hr' := h l.ft hc i hix
  simpa [List.getElem?_toArray, hi, Std.HashSet.contains_ofList] using hr'

/-- The fact types a write of f changes: f grown by the heads of the rules that say a leg of what it holds, for up to as
many rounds as there are rules, where that holds f and is closed under the rules, else f beside every head. -/
def chCand (S : CSchema) (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (f : String) : List String :=
  (closeRounds rs ix (fun r => [r.head]) S.rules.length (Std.HashSet.ofList [f]) #[f] [f]).toList

def chOfWith (S : CSchema) (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (f : String) :
    List String :=
  let c := chCand S rs ix f
  if c.contains f && chClosedIx rs ix c then c else f :: S.rules.map (·.head)

/-- The fact types a write of f changes, over the schema's own index. -/
def chOf (S : CSchema) (f : String) : List String := chOfWith S S.rules.toArray (saidIndex S.rules.toArray) f

theorem chOf_ok (S : CSchema) (f : String) : f ∈ chOf S f ∧ ChClosed S (chOf S f) := by
  by_cases h : ((chCand S S.rules.toArray (saidIndex S.rules.toArray) f).contains f &&
      chClosedIx S.rules.toArray (saidIndex S.rules.toArray) (chCand S S.rules.toArray (saidIndex S.rules.toArray) f))
        = true
  · simp only [chOf, chOfWith, h, ↓reduceIte]
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1, chClosedIx_sound h.2⟩
  · simp only [chOf, chOfWith, h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.mem_cons_self .., fun r hr _ => List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩

def rdOKB (S : CSchema) (c d : List String) : Bool :=
  (c.all fun f => d.contains f) && (S.rules.all fun r => !saysInB c r || (joinReads r).all fun f => d.contains f) &&
    (S.readLists.all fun fs => !touch c fs || fs.all fun f => d.contains f) &&
      S.rules.all fun r => !saysInB d r || (d.contains r.head && r.legs.all fun l => !l.neg || d.contains l.ft)

theorem rdOKB_sound {S : CSchema} {c d : List String} (h : rdOKB S c d = true) : RdOK S c d := by
  simp only [rdOKB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun f hf => by simpa using h1 f hf, fun r hr hs l hl => ?_, fun fs hfs ht f hf => ?_, fun r hr hs => ?_⟩
  · have := h2 r hr
    rw [saysInB_iff.mpr hs] at this
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at this
    exact this l.ft (List.mem_map_of_mem hl)
  · have := h3 fs hfs
    rw [ht] at this
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at this
    exact this f hf
  · have := h4 r hr
    rw [saysInB_iff.mpr hs] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨this.1, fun l hl hn => ?_⟩
    rcases this.2 l hl with h | h
    · rw [hn] at h; cases h
    · exact h

/-- rdOKB over the read lists rl, asking hash sets of c and d. -/
def rdOKH (S : CSchema) (rl : List (List String)) (c d : List String) : Bool :=
  let hc := Std.HashSet.ofList c
  let hd := Std.HashSet.ofList d
  (c.all fun f => hd.contains f) && (S.rules.all fun r => !saysInH hc r || (joinReads r).all fun f => hd.contains f) &&
    (rl.all fun fs => !(fs.any fun f => hc.contains f) || fs.all fun f => hd.contains f) &&
      S.rules.all fun r => !saysInH hd r || (hd.contains r.head && r.legs.all fun l => !l.neg || hd.contains l.ft)

theorem rdOKH_eq (S : CSchema) (c d : List String) : rdOKH S S.readLists c d = rdOKB S c d := by
  simp only [rdOKH, rdOKB, touch, saysInH_ofList, Std.HashSet.contains_ofList]

/-- What a write that changes c loads before the check: c, each leg of a rule that says a leg of c and each fact type a
read list reads where it reads one of c, grown by the head and denied legs of each rule that says a leg of what it
holds, for up to as many rounds as fs has fact types (ra the read lists by position and rx their index). -/
def rdCand (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (fs : List String)
    (ra : Array (List String)) (rx : Std.HashMap String (Array Nat)) (c : List String) : List String :=
  let base := firstNew {} (c ++ (indexed ix c).flatMap (fun i => (rs[i]?.map joinReads).getD []) ++
    (indexed rx c).flatMap fun i => ra[i]?.getD [])
  (closeRounds rs ix (fun r => r.head :: (r.legs.filter (·.neg)).map (·.ft)) fs.length
    (Std.HashSet.ofList base) base.toArray base).toList

/-- The fact types a write that changes c loads: the candidate where it is what LocalHyp asks, else c beside every
fact type the schema mentions (fs, with rl its read lists). -/
def rdOfWith (S : CSchema) (rs : Array Join.JRule) (ix : Std.HashMap String (Array Nat)) (fs : List String)
    (rl : List (List String)) (ra : Array (List String)) (rx : Std.HashMap String (Array Nat)) (c : List String) :
    List String :=
  let d := rdCand rs ix fs ra rx c
  if rdOKH S rl c d then d else c ++ fs

/-- The fact types a write that changes c loads, over the schema's own index and read lists. -/
def rdOf (S : CSchema) (c : List String) : List String :=
  rdOfWith S S.rules.toArray (saidIndex S.rules.toArray) S.allFTs S.readLists S.readLists.toArray
    (readIndex S.readLists.toArray) c

theorem rdOf_ok (S : CSchema) (c : List String) : RdOK S c (rdOf S c) := by
  by_cases h : rdOKH S S.readLists c (rdCand S.rules.toArray (saidIndex S.rules.toArray) S.allFTs
    S.readLists.toArray (readIndex S.readLists.toArray) c) = true
  · simp only [rdOf, rdOfWith, h, ↓reduceIte]
    rw [rdOKH_eq] at h
    exact rdOKB_sound h
  · simp only [rdOf, rdOfWith, h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun f hf => List.mem_append_left _ hf, fun r hr _ l hl => List.mem_append_right _ (leg_allFTs hr hl),
      fun fs hfs _ f hf => List.mem_append_right _ (read_allFTs hfs hf), fun r hr _ => ⟨List.mem_append_right _
        (head_allFTs hr), fun l hl _ => List.mem_append_right _ (leg_allFTs hr hl)⟩⟩

/-- The fact types a write of the fact types F changes: F, and each entry of one the schema mentions. -/
def chU (S : CSchema) (F : List String) : List String := F ++ (F.filter (· ∈ S.allFTs)).flatMap (chOf S)

/-- Each fact type the schema mentions, with the fact types a write of it changes. -/
def chTable (S : CSchema) : List (String × List String) := S.allFTs.map fun f => (f, chOf S f)

/-- Each fact type the schema mentions, with the fact types a write of it loads. -/
def rdTable (S : CSchema) : List (String × List String) := (chTable S).map fun p => (p.1, rdOf S p.2)

/-! The compiler computes each table with the schema's rules by position, their index, its fact types and its read
lists formed once for every entry, where each entry's chOf and rdOf form them again (`@[csimp]`,
chTable_eq_chTableFast, rdTable_eq_rdTableFast). -/

/-- chTable with the rules by position and their index formed once. -/
def chTableFast (S : CSchema) : List (String × List String) :=
  let rs := S.rules.toArray
  let ix := saidIndex rs
  S.allFTs.map fun f => (f, chOfWith S rs ix f)

@[csimp] theorem chTable_eq_chTableFast : @chTable = @chTableFast := by
  funext S
  rfl

/-- rdTable with the rules by position, their index, the schema's fact types and its read lists formed once. -/
def rdTableFast (S : CSchema) : List (String × List String) :=
  let rs := S.rules.toArray
  let ix := saidIndex rs
  let fs := S.allFTs
  let rl := S.readLists
  let ra := rl.toArray
  let rx := readIndex ra
  (fs.map fun f => (f, chOfWith S rs ix f)).map fun p => (p.1, rdOfWith S rs ix fs rl ra rx p.2)

@[csimp] theorem rdTable_eq_rdTableFast : @rdTable = @rdTableFast := by
  funext S
  rfl

/-- The entry of f in a table: the fact types of each row keyed f. -/
def look (tbl : List (String × List String)) (f : String) : List String :=
  (tbl.filter fun p => decide (f = p.1)).flatMap (·.2)

theorem mem_look_rd {S : CSchema} {g x : String} : x ∈ look (rdTable S) g ↔ g ∈ S.allFTs ∧ x ∈ rdOf S (chOf S g) := by
  simp only [look, rdTable, chTable, List.map_map, List.mem_flatMap, List.mem_filter, List.mem_map, Function.comp_def,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨f, hf, rfl⟩, rfl⟩, hx⟩
    exact ⟨hf, hx⟩
  · rintro ⟨hg, hx⟩
    exact ⟨_, ⟨⟨g, hg, rfl⟩, rfl⟩, hx⟩

/-- The fact types a write of the fact types F loads: F, and the entry of each. -/
def rdU (S : CSchema) (F : List String) : List String := F ++ F.flatMap (look (rdTable S))

/-- A fact type a write changes is the write's, or in the entry of one the schema mentions; a fact type the schema
mentions is in its own entry. -/
theorem mem_chU {S : CSchema} {F : List String} {x : String} (hx : x ∈ chU S F) (hm : x ∈ S.allFTs) :
    ∃ g ∈ F, g ∈ S.allFTs ∧ x ∈ chOf S g := by
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, hm, (chOf_ok S x).1⟩
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    have hg' := List.mem_filter.mp hg
    exact ⟨g, hg'.1, by simpa using hg'.2, hxg⟩

theorem mem_rdU {S : CSchema} {F : List String} {x : String} (hx : x ∈ rdU S F) (hm : x ∈ S.allFTs) :
    ∃ g ∈ F, g ∈ S.allFTs ∧ x ∈ rdOf S (chOf S g) := by
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, hm, (rdOf_ok S _).1 x (chOf_ok S x).1⟩
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    exact ⟨g, hg, mem_look_rd.mp hxg⟩

theorem chOf_sub_chU {S : CSchema} {F : List String} {g : String} (hg : g ∈ F) (hm : g ∈ S.allFTs) :
    Sub (chOf S g) (chU S F) := fun _ h =>
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simpa using hm⟩, h⟩)

theorem rdOf_sub_rdU {S : CSchema} {F : List String} {g : String} (hg : g ∈ F) (hm : g ∈ S.allFTs) :
    Sub (rdOf S (chOf S g)) (rdU S F) := fun _ h =>
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, mem_look_rd.mpr ⟨hm, h⟩⟩)

/-- A rule that says a leg of a write's changed fact types says a leg of one entry's. -/
theorem saysIn_chU {S : CSchema} {F : List String} {r : Join.JRule} (hr : r ∈ S.rules) (hs : SaysIn (chU S F) r) :
    ∃ g ∈ F, g ∈ S.allFTs ∧ SaysIn (chOf S g) r := by
  obtain ⟨l, hl, hn, hx⟩ := hs
  obtain ⟨g, hg, hm, hxg⟩ := mem_chU hx (leg_allFTs hr hl)
  exact ⟨g, hg, hm, l, hl, hn, hxg⟩

/-- A rule that says a leg of the fact types a write loads has its head and its denied legs loaded. -/
theorem rdU_closed {S : CSchema} {F : List String} {r : Join.JRule} (hr : r ∈ S.rules) (h : SaysIn (rdU S F) r) :
    r.head ∈ rdU S F ∧ ∀ l ∈ r.legs, l.neg = true → l.ft ∈ rdU S F := by
  obtain ⟨l, hl, hn, hx⟩ := h
  obtain ⟨g, hg, hm, hxg⟩ := mem_rdU hx (leg_allFTs hr hl)
  have h4 := (rdOf_ok S (chOf S g)).2.2.2 r hr ⟨l, hl, hn, hxg⟩
  exact ⟨rdOf_sub_rdU hg hm _ h4.1, fun l' hl' hn' => rdOf_sub_rdU hg hm _ (h4.2 l' hl' hn')⟩

/-- Where each rule says a leg and P is closed under the rules, so are P's facts of the fact types a write loads: a rule
that says a loaded fact type reads its denied legs' facts as P holds them and derives a loaded fact type, and one that
says none finds no fact of a leg it says. -/
theorem restrict_closed {S : CSchema} {P : List Fact} (F : List String)
    (hs : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) (hc : Sub (stepSpec S.rules P) P) :
    ∀ r ∈ S.rules, Sub (Join.derive (restrict (rdU S F) P) r) (restrict (rdU S F) P) := by
  intro r hr
  by_cases hsy : SaysIn (rdU S F) r
  · obtain ⟨hhd, hdn⟩ := rdU_closed hr hsy
    intro x hx
    have hxP : x ∈ Join.derive P r :=
      Join.derive_mono_on (fun _ _ _ v hv => (mem_restrict.mp hv).1)
        (fun l hl hn v hv => mem_restrict.mpr ⟨hv, hdn l hl hn⟩) x hx
    exact mem_restrict.mpr ⟨sub_step_iff.mp hc r hr x hxP, by rw [(derive_shape hx).1]; exact hhd⟩
  · obtain ⟨l0, hl0, hn0⟩ := hs r hr
    have he : ∀ v, (l0.ft, v) ∉ restrict (rdU S F) P := fun v hv => hsy ⟨l0, hl0, hn0, (mem_restrict.mp hv).2⟩
    rw [derive_nil_of_said hl0 hn0 he]
    intro _ h; cases h

/-- Where the schema's rules derive no fact type a rule denies and each say a leg, and P is closed under them, the fact
types of an input and their entries are what LocalHyp asks. -/
theorem localHyp_of {S : CSchema} {P I : List Fact} (hf : Join.DeniedFixed S.rules)
    (hs : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) (hc : Sub (stepSpec S.rules P) P) :
    LocalHyp S (chU S (I.map (·.1))) (rdU S (I.map (·.1))) P I := by
  refine ⟨hf, hs, hc, fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr h
    obtain ⟨g, hg, hm, hsg⟩ := saysIn_chU hr h
    exact chOf_sub_chU hg hm _ ((chOf_ok S g).2 r hr hsg)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
      have hg' := List.mem_filter.mp hg
      exact rdOf_sub_rdU hg'.1 (by simpa using hg'.2) _ ((rdOf_ok S _).1 x hxg)
  · intro r hr h l hl
    obtain ⟨g, hg, hm, hsg⟩ := saysIn_chU hr h
    exact rdOf_sub_rdU hg hm _ ((rdOf_ok S _).2.1 r hr hsg l hl)
  · intro fs hfs ht f hf
    obtain ⟨x, hxfs, hxc⟩ := touch_iff.mp ht
    obtain ⟨g, hg, hm, hxg⟩ := mem_chU hxc (read_allFTs hfs hxfs)
    exact rdOf_sub_rdU hg hm _ ((rdOf_ok S _).2.2.1 fs hfs (touch_iff.mpr ⟨x, hxfs, hxg⟩) f hf)
  · exact fun r hr h => rdU_closed hr h

/-- The keys of a table whose entry a constraint reading fs reads one of. -/
def touchIn (tbl : List (String × List String)) (fs : List String) : List String :=
  (tbl.filter fun p => touch p.2 fs).map (·.1)

/-- A table's entries by position, with the index of the fact types each entry's list holds (posIndex), formed once
for every constraint whose guard the table gives (Touch.at). -/
structure Touch where
  tz : List ((String × List String) × Nat)
  ix : Std.HashMap String (Array Nat)

def Touch.of (tbl : List (String × List String)) : Touch := ⟨tbl.zipIdx, posIndex (·.2) tbl⟩

/-- touchIn over the formed table: the keys of the entries the index lists under one of fs, in the table's order. -/
def Touch.at (t : Touch) (fs : List String) : List String :=
  let k := Std.HashSet.ofList (fs.flatMap fun f => (t.ix.getD f #[]).toList)
  (t.tz.filter fun p => k.contains p.2).map (·.1.1)

theorem Touch.at_of (tbl : List (String × List String)) (fs : List String) :
    (Touch.of tbl).at fs = touchIn tbl fs := by
  simp only [Touch.at, Touch.of, touchIn]
  conv => rhs; rw [← List.zipIdx_map_fst 0 tbl]
  rw [List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro p hp
  have hget := List.mem_zipIdx_iff_getElem?.mp hp
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap, mem_posIndex, touch,
    List.any_eq_true, hget, Option.some.injEq]
  constructor
  · rintro ⟨f, hf, x, rfl, hx⟩
    exact ⟨f, hf, by simpa using hx⟩
  · rintro ⟨f, hf, hx⟩
    exact ⟨f, hf, p.1, rfl, by simpa using hx⟩

/-- The written fact types whose entry a constraint reading fs reads a changed fact type of. -/
def touchSet (S : CSchema) (fs : List String) : List String := touchIn (chTable S) fs

theorem mem_touchSet {S : CSchema} {fs : List String} {f : String} :
    f ∈ touchSet S fs ↔ f ∈ S.allFTs ∧ touch (chOf S f) fs = true := by
  simp only [touchSet, touchIn, chTable, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨g, hg, rfl⟩, ht⟩, rfl⟩
    exact ⟨hg, ht⟩
  · rintro ⟨hf, ht⟩
    exact ⟨_, ⟨⟨f, hf, rfl⟩, ht⟩, rfl⟩

/-- A constraint reads a changed fact type of a write exactly where the write's fact types meet its touch set. -/
theorem touch_chU (S : CSchema) (F : List String) {fs : List String} (hfs : fs ∈ S.readLists) :
    touch (chU S F) fs = F.any fun f => (touchSet S fs).contains f := by
  apply Bool.eq_iff_iff.mpr
  rw [touch_iff]
  simp only [List.any_eq_true, List.contains_iff_mem, mem_touchSet]
  constructor
  · rintro ⟨x, hxfs, hxc⟩
    obtain ⟨g, hg, hm, hxg⟩ := mem_chU hxc (read_allFTs hfs hxfs)
    exact ⟨g, hg, hm, touch_iff.mpr ⟨x, hxfs, hxg⟩⟩
  · rintro ⟨g, hg, hm, ht⟩
    obtain ⟨x, hxfs, hxg⟩ := touch_iff.mp ht
    exact ⟨x, hxfs, chOf_sub_chU hg hm x hxg⟩

theorem validOn_ext (S : CSchema) {g g' : List String → Bool} (h : ∀ fs ∈ S.readLists, g fs = g' fs)
    (X : List Fact) : validOn S g X = validOn S g' X := by
  have hu : ∀ u ∈ S.ucs, g [u.1] = g' [u.1] := fun u hu =>
    h _ (by
      simp only [CSchema.readLists, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))))
  have hm : ∀ m ∈ S.mcs, g (mcReads m) = g' (mcReads m) := fun m hm =>
    h _ (by
      simp only [CSchema.readLists, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))))
  have ht : ∀ q ∈ S.tests, g (joinReads q) = g' (joinReads q) := fun q hq =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩)))
  have hx : ∀ x ∈ S.xucs, g (joinReads x) = g' (joinReads x) := fun x hx =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have hs : ∀ s ∈ S.subs, g (subReads s) = g' (subReads s) := fun s hs =>
    h _ (by simp only [CSchema.readLists, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩)
  have e1 : (S.ucs.all fun u => !g [u.1] || (ucSpec X u.1 u.2).isEmpty) =
      S.ucs.all fun u => !g' [u.1] || (ucSpec X u.1 u.2).isEmpty := all_congr' fun u hu' => by rw [hu u hu']
  have e2 : (S.mcs.all fun m => !g (mcReads m) || (mcSpec X m.1 m.2.1 m.2.2).isEmpty) =
      S.mcs.all fun m => !g' (mcReads m) || (mcSpec X m.1 m.2.1 m.2.2).isEmpty :=
    all_congr' fun m hm' => by rw [hm m hm']
  have e3 : (S.tests.all fun q => !g (joinReads q) || (Join.derive (withLits S.lits X) q).isEmpty) =
      S.tests.all fun q => !g' (joinReads q) || (Join.derive (withLits S.lits X) q).isEmpty :=
    all_congr' fun q hq => by rw [ht q hq]
  have e4 : (S.xucs.all fun x => !g (joinReads x) || (ucSpec (Join.derive X x) x.head (xucKs x)).isEmpty) =
      S.xucs.all fun x => !g' (joinReads x) || (ucSpec (Join.derive X x) x.head (xucKs x)).isEmpty :=
    all_congr' fun x hx' => by rw [hx x hx']
  have e5 : (S.subs.all fun s => !g (subReads s) || (subViol X s).isEmpty) =
      S.subs.all fun s => !g' (subReads s) || (subViol X s).isEmpty :=
    all_congr' fun s hs' => by rw [hs s hs']
  simp only [validOn, e1, e2, e3, e4, e5]

/-- The local create's verdict, guarded by the input: each constraint whose touch set meets the input's fact types. -/
def guardOf (S : CSchema) (I : List Fact) (fs : List String) : Bool := I.any fun x => (touchSet S fs).contains x.1

theorem validOn_guard (S : CSchema) (I X : List Fact) :
    validOn S (touch (chU S (I.map (·.1)))) X = validOn S (guardOf S I) X :=
  validOn_ext S (fun fs hfs => by rw [touch_chU S _ hfs, guardOf, List.any_map]; rfl) X

/-- create over a committed population and an input, read where the write lands: where the schema's rules derive
no fact type a rule denies and each say a leg, and P is closed under them and validates, the
closure of P and I validates exactly where the closure of the loaded facts and I passes the constraints the input's
guard picks, and it is P beside that closure. -/
theorem create_local {S : CSchema} {P I : List Fact} (hf : Join.DeniedFixed S.rules)
    (hs : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) (hc : Sub (stepSpec S.rules P) P) (hP : validSpec S P = true) :
    validSpec S (closeSpec S.rules (P ++ I)) =
        validOn S (guardOf S I) (closeSpec S.rules (restrict (rdU S (I.map (·.1))) P ++ I)) ∧
      Same (closeSpec S.rules (P ++ I)) (P ++ closeSpec S.rules (restrict (rdU S (I.map (·.1))) P ++ I)) := by
  have h := createL_local (localHyp_of (I := I) hf hs hc) hP
  exact ⟨by rw [h.1, validOn_guard], h.2⟩

/-! ### The local create as lambda

A store answers a write in two calls. readsF over the input answers the fact types to load (rdU of the input's fact
types, from the table the schema compiles to); the store loads its facts of those, P'; createLV over ⟨P', I⟩ closes
P' ++ I stratum by stratum, each by lambda's WHILE, and decides, of each constraint, only those whose touch set meets
the input's fact types (guardedF), answering the stratified model and T where they all hold and P' and F otherwise. Both
are proved under lambda's mu (reads_mu, createL_mu), and createL_store says what the two answer, of rules in one
stratum, of a store P that is closed and validates: T exactly where create over all of P answers T, and a closure that
is P's beside it. -/

/-- A list of fact types as atoms. -/
def atoms (fs : List String) : Obj := .q (fs.map .a)

/-- Over a population: whether one of its facts is of a fact type among fs. -/
def anyOfF (fs : List String) : Form :=
  .comp (.prim "not") (.comp (.prim "null") (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (atoms fs))))))

theorem evF_member_ft (fs : List String) (x : Fact) :
    evF (.comp (.prim "member") (.pair (.sel 1) (.const (atoms fs)))) x.obj = some (tv (fs.contains x.1)) := by
  rw [evF_comp, evF_pair, Fact.obj, evF_sel]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, evF_const]
  rw [evF_prim, atoms, member_atoms]

theorem isEmpty_filter {α : Type} (q : α → Bool) : ∀ L : List α, (L.filter q).isEmpty = !L.any q
  | [] => rfl
  | c :: cs => by
    cases h : q c <;> simp [h, isEmpty_filter q cs]

theorem anyOfF_correct (fs : List String) (I : List Fact) :
    evF (anyOfF fs) (popObj I) = some (tv (I.any fun x => fs.contains x.1)) := by
  have hf : evF (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (atoms fs))))) (popObj I) =
      some (.q ((I.filter fun x => fs.contains x.1).map Fact.obj)) := by
    rw [popObj, evF_filter]
    · rw [List.filter_map]
      congr 3
      apply List.filter_congr
      intro x _
      simp [evF_member_ft, holds_tv]
    · intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [evF_member_ft]
      rfl
  rw [anyOfF, evF_comp, evF_comp, hf, Option.bind_some, evF_prim, prim_null, Option.bind_some,
    evF_prim, prim_not, List.isEmpty_map, isEmpty_filter, Bool.not_not]

/-- A constraint's verdict v over the closure, decided where the input holds a fact of a fact type among ts, and T
otherwise; over ⟨closure, input⟩. -/
def guardedF (ts : List String) (v : Form) : Form :=
  .cond (.comp (anyOfF ts) (.sel 2)) (.comp v (.sel 1)) (.const T)

theorem guardedF_correct (ts : List String) (v : Form) (C I : List Fact) (b : Bool)
    (hv : evF v (popObj C) = some (tv b)) :
    evF (guardedF ts v) (.q [popObj C, popObj I]) = some (tv (!(I.any fun x => ts.contains x.1) || b)) := by
  have hg : evF (.comp (anyOfF ts) (.sel 2)) (.q [popObj C, popObj I]) =
      some (tv (I.any fun x => ts.contains x.1)) := by
    rw [evF_comp, evF_sel]
    exact anyOfF_correct ts I
  cases h : I.any fun x => ts.contains x.1
  · rw [h] at hg
    rw [guardedF, evF_cond_F _ _ _ _ hg, evF_const]
    rfl
  · rw [h] at hg
    rw [guardedF, evF_cond_T _ _ _ _ hg, evF_comp, evF_sel]
    simpa using hv

/-- Validation, guarded: each constraint decided only where the input meets its touch set. The table is computed
once. -/
def validLF (S : CSchema) : Form :=
  let t := Touch.of (chTable S)
  andAllF ((S.ucs.map fun u => guardedF (t.at [u.1]) (ucVF u.1 u.2)) ++
    (S.mcs.map fun m => guardedF (t.at (mcReads m)) (Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2))) ++
      (S.tests.map fun q => guardedF (t.at (joinReads q))
        (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)))) ++
        (S.xucs.map fun x => guardedF (t.at (joinReads x)) (xucVF x)) ++
          S.subs.map fun s => guardedF (t.at (subReads s)) (subVF s))

theorem validLF_correct (S : CSchema) (C I : List Fact) (h : PosOn S.mcPos C) :
    evF (validLF S) (.q [popObj C, popObj I]) = some (tv (validOn S (guardOf S I) C)) := by
  have ha := andAll_correct (.q [popObj C, popObj I])
    ((S.ucs.map fun u => (guardedF (touchSet S [u.1]) (ucVF u.1 u.2),
        !guardOf S I [u.1] || (ucSpec C u.1 u.2).isEmpty)) ++
      (S.mcs.map fun m => (guardedF (touchSet S (mcReads m)) (Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2)),
        !guardOf S I (mcReads m) || (mcSpec C m.1 m.2.1 m.2.2).isEmpty)) ++
        (S.tests.map fun q => (guardedF (touchSet S (joinReads q))
          (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q))),
          !guardOf S I (joinReads q) || (Join.derive (withLits S.lits C) q).isEmpty)) ++
          (S.xucs.map fun x => (guardedF (touchSet S (joinReads x)) (xucVF x),
            !guardOf S I (joinReads x) || (ucSpec (Join.derive C x) x.head (xucKs x)).isEmpty)) ++
            (S.subs.map fun s => (guardedF (touchSet S (subReads s)) (subVF s),
              !guardOf S I (subReads s) || (subViol C s).isEmpty)))
    (by
      intro fb hfb
      rcases List.mem_append.mp hfb with hmx | hs
      rotate_left
      · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hs
        exact guardedF_correct _ _ C I _ (subVF_correct C s)
      rcases List.mem_append.mp hmx with humt | hx
      · rcases List.mem_append.mp humt with hum | ht
        · rcases List.mem_append.mp hum with hu | hm
          · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
            exact guardedF_correct _ _ C I _ (ucVF_correct C u.1 u.2)
          · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
            refine guardedF_correct _ _ C I _ ?_
            rw [evF_comp, compileMC_correct C m.1 m.2.1 m.2.2
              (fun fp hfp => posOn_arity h (mc_role_pos hm' hfp))
              (posOn_arity h (mc_pos hm')), Option.bind_some, evF_prim, prim_null]
            simp
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
          refine guardedF_correct _ _ C I _ ?_
          rw [evF_comp, overLits_correct, JoinForm.compileJR_correct (withLits (litsFor S q) C) q, derive_litsFor,
            Option.bind_some, evF_prim, prim_null]
          simp
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
        exact guardedF_correct _ _ C I _ (xucVF_correct C x))
  simp only [List.map_append, List.map_map, Function.comp_def] at ha
  simp only [validLF, Touch.at_of]
  rw [show touchIn (chTable S) = touchSet S from rfl, ha]
  simp [validOn, List.all_append, Bool.and_assoc, Function.comp_def]

/-- The commit over ⟨local closure, loaded facts, input⟩: the closure and T where the guarded constraints hold, else the
loaded facts and F. -/
def commitLF (S : CSchema) : Form :=
  .cond (.comp (validLF S) (.pair (.sel 1) (.sel 3))) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F))

theorem commitL_correct (S : CSchema) (C P' I : List Fact) (h : PosOn S.mcPos C) :
    evF (commitLF S) (.q [popObj C, popObj P', popObj I]) =
      some (if validOn S (guardOf S I) C then .q [popObj C, T] else .q [popObj P', F]) := by
  have hv : evF (.comp (validLF S) (.pair (.sel 1) (.sel 3))) (.q [popObj C, popObj P', popObj I]) =
      some (tv (validOn S (guardOf S I) C)) := by
    rw [evF_comp, evF_pair]
    simp only [evF_sel]
    exact validLF_correct S C I h
  rw [commitLF]
  cases hb : validOn S (guardOf S I) C
  · rw [hb] at hv
    rw [evF_cond_F _ _ _ _ hv]
    simp [evF_pair, evF_sel, evF_const]
  · rw [hb] at hv
    rw [evF_cond_T _ _ _ _ hv]
    simp [evF_pair, evF_sel, evF_const]

/-- The local create over ⟨loaded facts, input⟩: the loaded facts with the input closed stratum by stratum, each by
lambda's WHILE, then the guarded commit. -/
def createLV (S : CSchema) : V :=
  form "COMP" [(commitLF S).toV,
    form "CONS" [form "COMP" [closeStrataV (strata S.rules), joinF.toV], (Form.sel 1).toV, (Form.sel 2).toV]]

def createLVLambda (S : CSchema) : String := vLambda (createLV S)

/-- What it answers. -/
def createLGSpec (S : CSchema) (P' I : List Fact) : Obj :=
  let C := stratSpec S.rules (P' ++ I)
  if validOn S (guardOf S I) C then .q [popObj C, T] else .q [popObj P', F]

theorem guardedF_fits (ts : List String) (v : Form) (C I : List Fact) (hv : Fits v (popObj C)) :
    Fits (guardedF ts v) (.q [popObj C, popObj I]) := by
  refine ⟨fits_pure _ (by simp [anyOfF, Form.usesDedup]) _, fun _ => ⟨trivial, fun u hu => ?_⟩, fun _ => trivial⟩
  rw [evF_sel] at hu
  cases hu
  exact hv

theorem validLF_fits (S : CSchema) (C I : List Fact) (hR : VerdictsFit S C) :
    Fits (validLF S) (.q [popObj C, popObj I]) := by
  apply fits_andAll
  intro f hf
  rcases List.mem_append.mp hf with hmx | hs
  rotate_left
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    exact guardedF_fits _ _ C I (fits_pure _ (by simp [subVF, Form.usesDedup, subViolF_noDedup]) _)
  rcases List.mem_append.mp hmx with humt | hx
  · rcases List.mem_append.mp humt with hum | ht
    · rcases List.mem_append.mp hum with hu | hm
      · obtain ⟨u, hmem, rfl⟩ := List.mem_map.mp hu
        exact guardedF_fits _ _ C I (ucVF_fits C u.1 u.2 (hR.1 u hmem))
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
        exact guardedF_fits _ _ C I (fits_pure _ (by simp [Form.usesDedup, compileMC_noDedup]) _)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
      exact guardedF_fits _ _ C I
        (fits_pure _ (by simp [Form.usesDedup, overLits_noDedup S q (JoinForm.compileJR_noDedup q)]) _)
  · obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hx
    exact guardedF_fits _ _ C I (xucVF_fits C x (hR.2 x hmem))

theorem commitL_fits (S : CSchema) (C P' I : List Fact) (hR : VerdictsFit S C) :
    Fits (commitLF S) (.q [popObj C, popObj P', popObj I]) := by
  refine ⟨⟨⟨trivial, trivial⟩, fun u hu => ?_⟩, fun _ => fits_pure _ rfl _, fun _ => fits_pure _ rfl _⟩
  rw [evF_pair] at hu
  simp only [evF_sel] at hu
  cases hu
  exact validLF_fits S C I hR

theorem prim_concat_map {α : Type} (g : α → List Obj) (L : List α) :
    prim "concat" (.q (L.map fun a => .q (g a))) = some (.q (L.flatMap g)) := by
  have h := prim_concat (L.map g)
  rw [List.map_map] at h
  rw [show (fun a => Obj.q (g a)) = Obj.q ∘ g from rfl, h]
  simp [List.flatMap]

/-- A fact type's entry in a table, over a fact: the rows keyed by its fact type, their lists joined. -/
def lookF (tbl : List (String × List String)) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.sel 2) (.sel 2)))
    (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2)))))
      (.comp (.prim "distl") (.pair (.sel 1) (.const (.q (tbl.map fun p => .q [.a p.1, atoms p.2])))))))

theorem lookF_correct (tbl : List (String × List String)) (x : Fact) :
    evF (lookF tbl) x.obj = some (atoms (look tbl x.1)) := by
  have hd : evF (.comp (.prim "distl") (.pair (.sel 1) (.const (.q (tbl.map fun p => .q [.a p.1, atoms p.2])))))
      x.obj = some (.q (tbl.map fun p => .q [.a x.1, .q [.a p.1, atoms p.2]])) := by
    rw [evF_comp, evF_pair, Fact.obj, evF_sel]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, evF_const]
    rw [evF_prim, prim_distl, List.map_map]
    rfl
  have he : ∀ p : String × List String, evF (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))
      (.q [.a x.1, .q [.a p.1, atoms p.2]]) = some (tv (decide (x.1 = p.1))) := by
    intro p
    simp only [evF_comp, evF_pair, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some,
      Nat.add_one_sub_one, List.getElem?_cons_succ, evF_prim, prim_eq, beq_atoms_eq]
  have hf : evF (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2)))))
      (.q (tbl.map fun p => .q [.a x.1, .q [.a p.1, atoms p.2]])) =
        some (.q ((tbl.filter fun p => decide (x.1 = p.1)).map fun p => .q [.a x.1, .q [.a p.1, atoms p.2]])) := by
    rw [evF_filter]
    · rw [List.filter_map]
      congr 3
      apply List.filter_congr
      intro p _
      simp [he, holds_tv]
    · intro y hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
      rw [he]
      rfl
  have ha : evF (.alpha (.comp (.sel 2) (.sel 2)))
      (.q ((tbl.filter fun p => decide (x.1 = p.1)).map fun p => .q [.a x.1, .q [.a p.1, atoms p.2]])) =
        some (.q ((tbl.filter fun p => decide (x.1 = p.1)).map fun p => .q (p.2.map .a))) := by
    rw [evF_alpha, mapM_map_some _ _ (fun p : String × List String => Obj.q (p.2.map .a))]
    · rfl
    · intro p _
      simp only [evF_comp, evF_sel, Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.bind_some, atoms]
  rw [lookF, evF_comp, evF_comp, evF_comp, hd, Option.bind_some, hf, Option.bind_some, ha, Option.bind_some,
    evF_prim, prim_concat_map (fun p : String × List String => p.2.map Obj.a)]
  simp [atoms, look, List.map_flatMap]

/-- Over the input: its fact types, then the entry of each in a table. -/
def tblReadsF (tbl : List (String × List String)) : Form :=
  .comp (.prim "concat") (.pair (.alpha (.sel 1)) (.comp (.prim "concat") (.alpha (lookF tbl))))

theorem tblReadsF_correct (tbl : List (String × List String)) (I : List Fact) :
    evF (tblReadsF tbl) (popObj I) = some (atoms (I.map (·.1) ++ (I.map (·.1)).flatMap (look tbl))) := by
  have h1 : evF (.alpha (.sel 1)) (popObj I) = some (atoms (I.map (·.1))) := by
    rw [popObj, evF_alpha, mapM_map_some _ _ (fun x : Fact => Obj.a x.1)]
    · simp [atoms, List.map_map, Function.comp_def]
    · intro x _
      rw [Fact.obj, evF_sel]
      rfl
  have h2 : evF (.comp (.prim "concat") (.alpha (lookF tbl))) (popObj I) =
      some (atoms ((I.map (·.1)).flatMap (look tbl))) := by
    rw [evF_comp, popObj, evF_alpha, mapM_map_some _ _ (fun x : Fact => atoms (look tbl x.1)) I
      (fun x _ => lookF_correct _ x)]
    simp only [Option.map_some, Option.bind_some, atoms]
    rw [evF_prim, prim_concat_map (fun x : Fact => (look tbl x.1).map Obj.a)]
    simp [List.map_flatMap, List.flatMap_map]
  rw [tblReadsF, evF_comp, evF_pair, h1, Option.bind_some, h2, Option.bind_some, Option.bind_some, evF_prim, atoms,
    atoms, prim_concat2]
  simp [atoms]

theorem tblReadsF_noDedup (tbl : List (String × List String)) : (tblReadsF tbl).usesDedup = false := by
  simp [tblReadsF, lookF, Form.usesDedup]

/-- Over the input: the fact types to load, its own and the entry of each. -/
def readsF (S : CSchema) : Form := tblReadsF (rdTable S)

def readsLambda (S : CSchema) : String := vLambda (readsF S).toV

theorem readsF_correct (S : CSchema) (I : List Fact) :
    evF (readsF S) (popObj I) = some (atoms (rdU S (I.map (·.1)))) :=
  tblReadsF_correct (rdTable S) I

theorem readsF_noDedup (S : CSchema) : (readsF S).usesDedup = false := tblReadsF_noDedup _

/-- Two populations with the same facts close to populations with the same facts. -/
theorem close_same_of_same (R : List Join.JRule) {A B : List Fact} (h : Same A B) :
    Same (closeSpec R A) (closeSpec R B) :=
  let n := rounds R A + rounds R B
  same_trans (close_iter R A n (Nat.le_add_right _ _))
    (same_trans (iterSpec_same R h n) (same_symm (close_iter R B n (Nat.le_add_left _ _))))

theorem validOn_same (S : CSchema) (g : List String → Bool) {A B : List Fact} (h : Same A B) :
    validOn S g A = validOn S g B :=
  validOn_congr S g fun _ _ _ ft _ v => h (ft, v)

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- readsF under the mu: lambda's evaluator answers the fact types to load. -/
theorem reads_mu (S : CSchema) (I : List Fact) :
    Den defs reg (readsF S).toV (popObj I).toV = some (atoms (rdU S (I.map (·.1)))).toV :=
  bridge_pure hd _ (readsF_noDedup S) _ _ (readsF_correct S I)

/-- The local create under the mu: lambda's evaluator, running createLV, answers the local stratified model and T where
the guarded constraints hold and the loaded facts and F otherwise, wherever theta:dedup answers as the core's dedup does
and VerdictsFit holds of that model. -/
theorem createL_mu (hdd : DedupSpec defs reg) (S : CSchema) (hS : WF S) (P' I : List Fact)
    (h : PosOn S.mcPos (P' ++ I)) (hR : VerdictsFit S (stratSpec S.rules (P' ++ I))) :
    Den defs reg (createLV S) (Obj.q [popObj P', popObj I]).toV = some (createLGSpec S P' I).toV := by
  have hb := hd.base
  have hC := closeStrataV_den (reg := reg) hd (strata S.rules) (P' ++ I)
  rw [createLV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ rfl _ _ (joinF_correct P' I)]
  simp only [Option.pure_def, Option.bind_some]
  rw [hC, bridge_pure hd (.sel 1) rfl _ (popObj P') (by rw [evF_sel]; rfl),
    bridge_pure hd (.sel 2) rfl _ (popObj I) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.map_some]
  have hq : V.q #[(popObj (stratSpec S.rules (P' ++ I))).toV, (popObj P').toV, (popObj I).toV] =
      (Obj.q [popObj (stratSpec S.rules (P' ++ I)), popObj P', popObj I]).toV := by simp [Obj.toV, Obj.toVL]
  rw [show closeStrata (strata S.rules) (P' ++ I) = stratSpec S.rules (P' ++ I) from rfl, hq,
    bridge hd (commitLF S) (fun _ => hdd) _ _ (commitL_fits S _ P' I hR)
      (commitL_correct S (stratSpec S.rules (P' ++ I)) P' I (stratSpec_posOn S.rules hS.1 _ h))]
  rfl

end mu

/-- What the store's two calls answer of a store P that is closed under the rules and validates, where every rule says
a leg and derives no fact type a rule denies: loading any P' with the facts of P of the fact types readsF names, the
local create answers T exactly where create over all of P answers T, and its closure is the whole closure's facts
beyond P. -/
theorem createL_store {S : CSchema} {P P' I : List Fact} (hf : Join.DeniedFixed S.rules)
    (hs : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) (hc : Sub (stepSpec S.rules P) P) (hP : validSpec S P = true)
    (hL : Same P' (restrict (rdU S (I.map (·.1))) P)) :
    validSpec S (closeSpec S.rules (P ++ I)) = validOn S (guardOf S I) (closeSpec S.rules (P' ++ I)) ∧
      Same (closeSpec S.rules (P ++ I)) (P ++ closeSpec S.rules (P' ++ I)) := by
  have h := create_local (I := I) hf hs hc hP
  have hcl : Same (closeSpec S.rules (P' ++ I)) (closeSpec S.rules (restrict (rdU S (I.map (·.1))) P ++ I)) :=
    close_same_of_same S.rules fun x => by simp only [List.mem_append, hL x]
  refine ⟨by rw [h.1, validOn_same S _ hcl], fun x => (h.2 x).trans ?_⟩
  simp only [List.mem_append, hcl x]

/-- Beside the paper's results: a write is checked where it lands. Where every rule says a leg, over a store P closed
under the rules that validates, and any P' with the facts of P of the fact types readsF names for an input I (in any
order, with repeats): lambda's evaluator answers readsF and the local create (createLV over ⟨P', I⟩) as their
specifications say, wherever the facts in P' and I hold a value at each position the mandatory constraints read and
VerdictsFit holds of the local stratified model. Where no rule derives a fact type a rule denies, so the rules are one
stratum, the local create answers T exactly where closing all of P and I validates, with a closure that, beside P, has
the same facts as the whole closure; and where P is the closure of its entered facts, as create commits it, I holds no
fact of a fact type a rule derives or denies, and the schema has no aggregate, the same holds of create's model, the
closure of the entered facts of P and I (close_entered). So a host answers such a write by loading the facts of the fact
types readsF names, not the store; a write of a fact type a rule derives or denies, or to a schema of more than one
stratum or with an aggregate, which reads every fact of the fact types it folds, is answered by create over the store.
-/
def LocalWrite (reg : Reg) (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) →
  ∀ (P P' I : List Fact), Sub (stepSpec S.rules P) P → validSpec S P = true →
    Same P' (restrict (rdU S (I.map (·.1))) P) → PosOn S.mcPos (P' ++ I) →
    VerdictsFit S (stratSpec S.rules (P' ++ I)) →
      Den dedupTable reg (readsF S).toV (popObj I).toV = some (atoms (rdU S (I.map (·.1)))).toV ∧
      Den dedupTable reg (createLV S) (Obj.q [popObj P', popObj I]).toV = some (createLGSpec S P' I).toV ∧
      (Join.DeniedFixed S.rules →
        validSpec S (stratSpec S.rules (P ++ I)) = validOn S (guardOf S I) (stratSpec S.rules (P' ++ I)) ∧
        Same (stratSpec S.rules (P ++ I)) (P ++ stratSpec S.rules (P' ++ I)) ∧
        (Sub P (stratSpec S.rules (entered S.rules P)) → (∀ x ∈ I, ∀ r ∈ S.rules, r.head ≠ x.1) →
          (∀ x ∈ I, ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.neg = true → l.ft ≠ x.1) → S.aggs = [] →
          validSpec S (modelSpec S (entered S.lv (P ++ I))) =
            validOn S (guardOf S I) (stratSpec S.rules (P' ++ I)) ∧
          Same (modelSpec S (entered S.lv (P ++ I))) (P ++ stratSpec S.rules (P' ++ I))))

theorem localWrite (reg : Reg) (S : CSchema) (hS : WF S) : LocalWrite reg S :=
  fun hs P P' I hc hP hL h hR =>
    ⟨reads_mu dedupTable_core S I,
      createL_mu dedupTable_core (dedupSpec dedupTable_defs) S hS P' I h hR, fun hf => by
        simp only [stratSpec_fixed hf]
        have hl := createL_store hf hs hc hP hL
        exact ⟨hl.1, hl.2, fun hE hIh hId ha => by
          rw [modelSpec_nil ha, CSchema.lv_nil ha, stratSpec_fixed hf]
          have he := close_entered hf hE hIh hId
          exact ⟨(validSpec_same S he).trans hl.1, fun x => (he x).trans (hl.2 x)⟩⟩⟩

end Core
