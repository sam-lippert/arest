import LambdaHost.Core.MembershipImpact
import LambdaHost.Core.JoinDelta

/-! What can change when a signed edit changes only membership at a set of
types? Isolate that root. The other roots still follow the ordinary plan.
An absent role is evidence only with a complete indexed reply. A stored
conclusion counts only if it is retained through the edit. -/
namespace Core.MembershipImpact
open Finiteness

def AtTypes (ik : String) (ns : List String) (P Q : List Fact) : Prop :=
  ∀ k xs, ¬ ((k,xs) ∈ P ↔ (k,xs) ∈ Q) → k = ik ∧ ∃ n ∈ ns, xs[1]? = some n

private theorem selected {ik : String} {ls : List Join.Leg} {keys : List String}
    (ok : ls.mapM (fixed ik) = some keys) (l : Join.Leg) (hl : l ∈ ls) :
    ∃ n ∈ keys, l.args[1]? = some (.val n) := by
  induction ls generalizing keys with
  | nil => simp at hl
  | cons a tail ih =>
    cases h : fixed ik a with
    | none => simp [h] at ok
    | some n =>
      cases ht : tail.mapM (fixed ik) with
      | none => simp [h, ht] at ok
      | some ks =>
        simp [h, ht] at ok
        subst keys
        rcases List.mem_cons.mp hl with rfl | mem
        · refine ⟨n, by simp, ?_⟩
          unfold fixed at h
          split at h
          · split at h <;> simp_all
          · contradiction
        · obtain ⟨v,hv,eq⟩ := ih ht mem
          exact ⟨v, List.mem_cons_of_mem _ hv, eq⟩

/-- The lookup for a touched literal returns every leg of its check.
A check with no selected literal gives the same facts, even for a
denied subtype or repeated player and with literal overlays. -/
theorem checkCoverage {S : CSchema} {ik : String} {q : Join.JRule}
    {ns keys : List String} {P Q : List Fact}
    (hq : q ∈ S.tests) (typed : checkKeys ik q = some keys) (edit : AtTypes ik ns P Q) :
    (∃ n ∈ ns, (n, joinReads q) ∈ checkTable S ik) ∨
      Same (Join.derive (withLits S.lits P) q) (Join.derive (withLits S.lits Q) q) := by
  by_cases missed : ∃ n ∈ ns, (n, joinReads q) ∈ checkTable S ik
  · exact .inl missed
  right
  apply JoinSlice.test_same
  intro l hl xs matchRow
  apply Classical.byContradiction
  intro diff
  obtain ⟨eq,n,hn,atN⟩ := edit _ _ diff
  obtain ⟨v,hv,arg⟩ := selected typed l (List.mem_filter.mpr ⟨hl,by simp [eq]⟩)
  have : n = v := Option.some.inj (atN.symm.trans (matchRow _ _ arg))
  subst v
  exact missed ⟨n, hn, List.mem_flatMap.mpr ⟨q, hq, by simp [typed, hv]⟩⟩

/-- A certificate for one rule. Positive variables connect role probes
to the very same player in the primary reading. -/
def Covered (ik : String) (ns : List String) (p : Probes) (r : Join.JRule) : Prop :=
  ∀ l ∈ r.legs, l.ft = ik →
    (∃ n, l.args[1]? = some (.val n) ∧ n ∉ ns) ∨
    (l.neg = false ∧ ∃ v, l.args[1]? = some (.var v) ∧
      ((∃ w ∈ r.legs, w.neg = false ∧ ∃ i, w.args[i]? = some (.var v) ∧ (w.ft,i+1) ∈ p.absent) ∨
       (∃ tail, (r.head,tail) ∈ p.present ∧ r.out = .var v :: tail.map Join.Arg.val)))

def Evidence (ns : List String) (p : Probes) (rows kept : List Fact) : Prop :=
  (∀ k i, (k,i+1) ∈ p.absent → ∀ xs, (k,xs) ∈ rows → ∀ n ∈ ns, xs[i]? ≠ some n) ∧
  (∀ k tail, (k,tail) ∈ p.present → ∀ n ∈ ns, (k,n :: tail) ∈ kept)

/-- A new derivation reachable only via this root is either impossible
or has its complete output among the retained rows. Apply in reverse
with the pre-edit evidence for a withdrawal. -/
theorem covered {ik : String} {ns : List String} {p : Probes} {r : Join.JRule}
    {P Q kept : List Fact} (cert : Covered ik ns p r) (edit : AtTypes ik ns P Q)
    (evidence : Evidence ns p Q kept) (f : Fact) (fresh : f ∈ Join.derive Q r)
    (old : f ∉ Join.derive P r) : f ∈ kept := by
  have neg : ∀ l ∈ r.legs, l.neg = true → ∀ xs, JoinSlice.Matches l xs →
      ((l.ft,xs) ∈ P ↔ (l.ft,xs) ∈ Q) := by
    intro l hl hn xs hm
    apply Classical.byContradiction
    intro diff
    obtain ⟨eq,n,mem,pos⟩ := edit _ _ diff
    rcases cert l hl eq with ⟨v,hv,out⟩ | ⟨no,_⟩
    · have := Option.some.inj (pos.symm.trans (hm 1 v hv))
      exact out (this ▸ mem)
    · simp [hn] at no
  obtain ⟨σ, out, rows, l, hl, pos, lost⟩ := JoinDelta.changed neg fresh old
  obtain ⟨ikLeg,n,mem,atN⟩ := edit _ _ (fun h => lost (h.mpr (rows l hl pos)))
  rcases cert l hl ikLeg with ⟨c, hc, outside⟩ | ⟨_, v, hv, guard⟩
  · simp [hc, Join.ev] at atN
    exact False.elim (outside (atN.symm ▸ mem))
  · simp [hv, Join.ev] at atN
    rcases guard with ⟨w,hw,yes,i,hi,probe⟩ | ⟨tail,probe,output⟩
    · exact False.elim (evidence.1 _ _ probe _ (rows w hw yes) _ mem (by simp [hi, Join.ev, atN]))
    · rw [out,output]
      simpa [Join.ev, List.map_map, Function.comp_def, atN] using evidence.2 _ _ probe n mem

/-- The second role of membership plays an object type. Its mandatory
roles do not require all other players of that type when the bound
replies already supply witnesses for each changed name. -/
theorem mandatoryCovered {ik k : String} {j : Nat} {ns : List String} {P Q : List Fact}
    {ps : List (String × Nat)} (edit : AtTypes ik ns P Q) (other : k ≠ ik)
    (typed : ∀ p ∈ ps, p.1 = ik → p.2 = 1)
    (replies : ∀ n ∈ ns, JoinSlice.Witness Q k j n) :
    ∀ x ∈ mcSpec Q ps k j, x ∈ mcSpec P ps k j := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  rcases JoinSlice.changed ⟨hx, missing⟩ with ⟨p,hp,r,added,old,pos⟩ | ⟨r,prior,lost,_⟩
  · obtain ⟨key,n,mem,arg⟩ := edit _ _ (fun h => old (h.mpr added))
    rw [typed p hp key, arg] at pos
    have no := ((JoinSlice.violation Q ps k j x).mp hx).2
    exact no (replies x (Option.some.inj pos ▸ mem))
  · exact other (edit _ _ (fun h => lost (h.mp prior))).1

/-- The probe count uses distinct pairs and distinct types, independently
of the number of rows stored for other types. -/
def requests (p : Probes) (ns : List String) :=
  p.roles.flatMap fun role => ns.eraseDups.map (role, ·)

theorem probeBound (p : Probes) (ns : List String) :
    (requests p ns).length ≤ p.roles.length * ns.length := by
  have exactCount : (requests p ns).length = p.roles.length * ns.eraseDups.length := by
    unfold requests
    induction p.roles with
    | nil => simp
    | cons a tail ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [exactCount]
  exact Nat.mul_le_mul_left _ (length_eraseDups_le _ ns (Nat.le_refl _))

structure SliceCorrect : Prop where
  mandatory : ∀ ik k j ns P Q (ps : List (String × Nat)), AtTypes ik ns P Q → k ≠ ik →
    (∀ p ∈ ps, p.1 = ik → p.2 = 1) → (∀ n ∈ ns, JoinSlice.Witness Q k j n) →
    ∀ x ∈ mcSpec Q ps k j, x ∈ mcSpec P ps k j
  checks : ∀ S ik q ns keys P Q, q ∈ S.tests → checkKeys ik q = some keys → AtTypes ik ns P Q →
    (∃ n ∈ ns, (n, joinReads q) ∈ checkTable S ik) ∨
    Same (Join.derive (withLits S.lits P) q) (Join.derive (withLits S.lits Q) q)
  support : ∀ ik ns p r P Q kept, Covered ik ns p r → AtTypes ik ns P Q → Evidence ns p Q kept →
    ∀ f, f ∈ Join.derive Q r → f ∉ Join.derive P r → f ∈ kept
  probes : ∀ p ns, (requests p ns).length ≤ p.roles.length * ns.length

theorem sliceCorrect : SliceCorrect where
  mandatory := fun _ _ _ _ _ _ _ => mandatoryCovered
  checks := fun _ _ _ _ _ _ _ => checkCoverage
  support := fun _ _ _ _ _ _ _ => covered
  probes := probeBound

end Core.MembershipImpact
