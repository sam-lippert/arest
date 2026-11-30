/-
The paper's Proposition 3 (Derivability), and the corollaries that rest on it: 4 (application-policy
representability: authorization, validation, rate limits and transformations), 5 (subscription) and 6 (closure under
admitted extension), each at the end of the file.

Proposition 3: every component of an entity's representation, namely the selectors on its
facts, the derived facts, the constraint violations and the caller's links, is (rho f):P for some object f.

Read as it stands the claim is empty: a constant form answers any value, so every value is (rho (const v)):P. What it
says is that the form is a function of the schema, the entity and the caller alone, and that the one form answers the
component for every population: there is an f with kappa P = (rho f):P for all P. That is proved here for each
component. Each is first defined directly, as list code over the population's facts; the theorem is that the direct
definition is exactly the application of a form built from Backus's combining forms (selector, constant,
composition, construction by apndl, condition, apply-to-all, filter, equality, distl, distr, concatenation). No
value of the representation arises outside rho.

The objects are atoms, numbers and sequences, with bottom an atom. A population is a sequence of facts, a fact <ft, a, b> a
binary fact type's name and its two role values.
-/
namespace Derivability

inductive Obj where
  | atom (s : String)
  | num (n : Nat)
  | seq (xs : List Obj)

-- equality of objects is decidable, by structure (Lean derives it for no nested inductive here, so it is written)
mutual
def Obj.decEq : (a b : Obj) → Decidable (a = b)
  | .atom s, .atom t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .num m, .num n => if h : m = n then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .atom _, .num _ => isFalse (by intro h; cases h)
  | .atom _, .seq _ => isFalse (by intro h; cases h)
  | .num _, .atom _ => isFalse (by intro h; cases h)
  | .num _, .seq _ => isFalse (by intro h; cases h)
  | .seq _, .atom _ => isFalse (by intro h; cases h)
  | .seq _, .num _ => isFalse (by intro h; cases h)
  | .seq xs, .seq ys =>
    match Obj.decEqList xs ys with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
def Obj.decEqList : (as bs : List Obj) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | a :: as, b :: bs =>
    match Obj.decEq a b, Obj.decEqList as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse (by intro h; cases h; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro h; cases h; exact h₂ rfl)
end

instance : DecidableEq Obj := Obj.decEq

def T : Obj := .atom "T"
def F : Obj := .atom "F"
def bot : Obj := .atom "⊥"

theorem T_ne_F : T ≠ F := by
  intro h
  injection h with h
  exact absurd h (by decide)

/-- The combining forms. `apndl f g` is Backus's apndl∘[f, g]: f's value put before the sequence g answers, so a
construction [f₁, …, fₙ] is apndl f₁ (apndl f₂ (… nil)). -/
inductive Form where
  | id
  | sel (i : Nat)
  | const (o : Obj)
  | comp (f g : Form)
  | apndl (f g : Form)
  | cond (p f g : Form)
  | alpha (f : Form)
  | filter (p : Form)
  | eq
  | distl
  | distr
  | concat
  | length
  | lt

/-- (rho f):x, total: an application outside a form's domain answers bottom. `sel i` is 0-based. -/
def apply : Form → Obj → Obj
  | .id, x => x
  | .sel i, .seq xs => xs.getD i bot
  | .sel _, _ => bot
  | .const o, _ => o
  | .comp f g, x => apply f (apply g x)
  | .apndl f g, x =>
    match apply g x with
    | .seq ys => .seq (apply f x :: ys)
    | _ => bot
  | .cond p f g, x => if apply p x = T then apply f x else apply g x
  | .alpha f, .seq xs => .seq (xs.map fun y => apply f y)
  | .alpha _, _ => bot
  | .filter p, .seq xs => .seq (xs.filter fun y => decide (apply p y = T))
  | .filter _, _ => bot
  | .eq, .seq [a, b] => if a = b then T else F
  | .eq, _ => bot
  | .distl, .seq [a, .seq ys] => .seq (ys.map fun y => .seq [a, y])
  | .distl, _ => bot
  | .distr, .seq [.seq ys, b] => .seq (ys.map fun y => .seq [y, b])
  | .distr, _ => bot
  | .concat, .seq xs => .seq (xs.flatMap fun y => match y with | .seq zs => zs | _ => [])
  | .concat, _ => bot
  | .length, .seq xs => .num xs.length
  | .length, _ => bot
  | .lt, .seq [.num a, .num b] => if a < b then T else F
  | .lt, _ => bot

/-! Forms built from the primitive ones. -/

def nil : Form := .const (.seq [])
/-- [f, g] -/
def pair (f g : Form) : Form := .apndl f (.apndl g nil)
/-- [f, g, h] -/
def triple (f g h : Form) : Form := .apndl f (.apndl g (.apndl h nil))
/-- eq∘[f, g] -/
def eqOf (f g : Form) : Form := .comp .eq (pair f g)
/-- p or q, and p and q, and not p, as conditions -/
def orF (p q : Form) : Form := .cond p (.const T) q
def andF (p q : Form) : Form := .cond p q (.const F)
def notF (p : Form) : Form := .cond p (.const F) (.const T)
/-- f∘sel i -/
def at' (i : Nat) (f : Form) : Form := .comp f (.sel i)

@[simp] theorem apply_pair (f g : Form) (x : Obj) : apply (pair f g) x = .seq [apply f x, apply g x] := rfl
@[simp] theorem apply_triple (f g h : Form) (x : Obj) :
    apply (triple f g h) x = .seq [apply f x, apply g x, apply h x] := rfl
@[simp] theorem apply_eqOf (f g : Form) (x : Obj) :
    apply (eqOf f g) x = if apply f x = apply g x then T else F := rfl
@[simp] theorem apply_comp (f g : Form) (x : Obj) : apply (.comp f g) x = apply f (apply g x) := rfl
@[simp] theorem apply_const (o x : Obj) : apply (.const o) x = o := rfl
@[simp] theorem apply_sel (i : Nat) (xs : List Obj) : apply (.sel i) (.seq xs) = xs.getD i bot := rfl
@[simp] theorem apply_cond (p f g : Form) (x : Obj) :
    apply (.cond p f g) x = if apply p x = T then apply f x else apply g x := rfl
@[simp] theorem apply_filter (p : Form) (xs : List Obj) :
    apply (.filter p) (.seq xs) = .seq (xs.filter fun y => decide (apply p y = T)) := rfl
@[simp] theorem apply_alpha (f : Form) (xs : List Obj) :
    apply (.alpha f) (.seq xs) = .seq (xs.map fun y => apply f y) := rfl

/-- a condition form answers T exactly where the test holds -/
theorem eqOf_T (f g : Form) (x : Obj) : apply (eqOf f g) x = T ↔ apply f x = apply g x := by
  simp only [apply_eqOf]
  split
  · simp_all
  · simp_all [T_ne_F.symm]

theorem orF_T (p q : Form) (x : Obj) : apply (orF p q) x = T ↔ apply p x = T ∨ apply q x = T := by
  simp only [orF, apply_cond, apply_const]
  split <;> simp_all

theorem andF_T (p q : Form) (x : Obj) : apply (andF p q) x = T ↔ apply p x = T ∧ apply q x = T := by
  simp only [andF, apply_cond, apply_const]
  split <;> simp_all [T_ne_F.symm]

theorem notF_T (p : Form) (x : Obj) : apply (notF p) x = T ↔ ¬ apply p x = T := by
  simp only [notF, apply_cond, apply_const]
  split <;> simp_all [T_ne_F.symm]

/-! The parts of a fact, defined directly. -/

/-- a fact's type, its first role and its second role, as sel 0, 1 and 2 read them -/
def ftOf : Obj → Obj | .seq xs => xs.getD 0 bot | _ => bot
def r1 : Obj → Obj | .seq xs => xs.getD 1 bot | _ => bot
def r2 : Obj → Obj | .seq xs => xs.getD 2 bot | _ => bot

theorem apply_sel0 (x : Obj) : apply (.sel 0) x = ftOf x := by cases x <;> rfl
theorem apply_sel1 (x : Obj) : apply (.sel 1) x = r1 x := by cases x <;> rfl
theorem apply_sel2 (x : Obj) : apply (.sel 2) x = r2 x := by cases x <;> rfl

/-- A population read as its facts: a population that is not a sequence has none. -/
def facts : Obj → List Obj | .seq xs => xs | _ => []

/-! Component 1: the selectors on e's facts, the facts e plays a role in. -/

def factsOf (e : Obj) (P : Obj) : Obj :=
  match P with
  | .seq fs => .seq (fs.filter fun f => decide (r1 f = e ∨ r2 f = e))
  | _ => bot

def mentionsF (e : Obj) : Form := orF (eqOf (.sel 1) (.const e)) (eqOf (.sel 2) (.const e))

theorem mentionsF_T (e f : Obj) : apply (mentionsF e) f = T ↔ (r1 f = e ∨ r2 f = e) := by
  simp only [mentionsF, orF_T, eqOf_T, apply_sel1, apply_sel2, apply_const]

theorem factsOf_derivable (e : Obj) : ∃ φ : Form, ∀ P, factsOf e P = apply φ P := by
  refine ⟨.filter (mentionsF e), fun P => ?_⟩
  cases P with
  | atom s => rfl
  | num n => rfl
  | seq fs =>
    simp only [factsOf, apply_filter]
    congr 1
    apply List.filter_congr
    intro f _
    simp only [mentionsF_T]

/-- two maps that agree on a list's members flatten it alike -/
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-! A join of two fact types' facts: every pair <a, b> of an A fact and a B fact, in order, kept where `test` holds
of it and made into what `make` answers of it. A derivation rule and a uniqueness constraint are both of this shape. -/

def ofTypeF (n : Obj) : Form := .filter (eqOf (.sel 0) (.const n))
def pairsF (A B : Obj) : Form := .comp .concat (.comp (.alpha .distl) (.comp .distr (pair (ofTypeF A) (ofTypeF B))))
def joinF (A B : Obj) (test make : Form) : Form := .comp (.alpha make) (.comp (.filter test) (pairsF A B))

def ofType (n : Obj) (fs : List Obj) : List Obj := fs.filter fun f => decide (ftOf f = n)

theorem apply_ofTypeF (n : Obj) (fs : List Obj) : apply (ofTypeF n) (.seq fs) = .seq (ofType n fs) := by
  simp only [ofTypeF, apply_filter, ofType]
  congr 1
  apply List.filter_congr
  intro f _
  simp only [eqOf_T, apply_sel0, apply_const]

theorem concat_distl (as bs : List Obj) :
    apply .concat (apply (.alpha .distl) (apply .distr (.seq [.seq as, .seq bs])))
      = .seq (as.flatMap fun a => bs.map fun b => .seq [a, b]) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [apply, List.map_cons, List.flatMap_cons] at ih ⊢
    injection ih with ih
    rw [ih]

theorem apply_pairsF (A B : Obj) (fs : List Obj) :
    apply (pairsF A B) (.seq fs) = .seq ((ofType A fs).flatMap fun a => (ofType B fs).map fun b => .seq [a, b]) := by
  simp only [pairsF, apply_comp, apply_pair, apply_ofTypeF]
  exact concat_distl _ _

theorem apply_joinF (A B : Obj) (test make : Form) (fs : List Obj) :
    apply (joinF A B test make) (.seq fs)
      = .seq ((ofType A fs).flatMap fun a =>
          ((ofType B fs).filter fun b => decide (apply test (.seq [a, b]) = T)).map fun b => apply make (.seq [a, b])) := by
  simp only [joinF, apply_comp, apply_pairsF, apply_filter, apply_alpha, List.filter_flatMap, List.map_flatMap,
    List.filter_map, List.map_map]
  rfl

/-- On a population that is not a sequence, a join answers bottom. -/
theorem apply_joinF_atom (A B : Obj) (test make : Form) (s : String) : apply (joinF A B test make) (.atom s) = bot := rfl

/-! Component 2: the derived facts. A rule <R, A, B> derives x R z wherever x A y and y B z: the population's own
pairs, joined on the role they share, which is how an authorization reads ("a User may access a Domain iff the User
belongs to an Organization that manages it"). -/

def joinRule (R A B : Obj) (P : Obj) : Obj :=
  match P with
  | .seq fs => .seq ((ofType A fs).flatMap fun a =>
      ((ofType B fs).filter fun b => decide (r2 a = r1 b)).map fun b => .seq [R, r1 a, r2 b])
  | _ => bot

def ruleTestF : Form := eqOf (at' 0 (.sel 2)) (at' 1 (.sel 1))
def ruleMakeF (R : Obj) : Form := triple (.const R) (at' 0 (.sel 1)) (at' 1 (.sel 2))
def ruleF (R A B : Obj) : Form := joinF A B ruleTestF (ruleMakeF R)

theorem joinRule_derivable (R A B : Obj) : ∀ P, joinRule R A B P = apply (ruleF R A B) P := by
  intro P
  cases P with
  | atom s => rfl
  | num n => rfl
  | seq fs =>
    simp only [joinRule, ruleF, apply_joinF]
    congr 1
    apply flatMap_congr'
    intro a _
    have hf : ((ofType B fs).filter fun b => decide (r2 a = r1 b))
        = (ofType B fs).filter fun b => decide (apply ruleTestF (.seq [a, b]) = T) := by
      apply List.filter_congr
      intro b _
      simp only [ruleTestF, eqOf_T, at', apply_comp, apply_sel, apply_sel1, apply_sel2]
      rfl
    rw [hf]
    apply List.map_congr_left
    intro b _
    simp only [ruleMakeF, apply_triple, apply_const, at', apply_comp, apply_sel, apply_sel1, apply_sel2]
    rfl

/-! Component 3: the violations. A uniqueness constraint over the first role of A is violated by every pair of A
facts with the same first role and different second ones; each violation is the pair. -/

def uniqViol (A : Obj) (P : Obj) : Obj :=
  match P with
  | .seq fs => .seq ((ofType A fs).flatMap fun a =>
      ((ofType A fs).filter fun b => decide (r1 a = r1 b ∧ r2 a ≠ r2 b)).map fun b => .seq [a, b])
  | _ => bot

def uniqTestF : Form := andF (eqOf (at' 0 (.sel 1)) (at' 1 (.sel 1))) (notF (eqOf (at' 0 (.sel 2)) (at' 1 (.sel 2))))
def uniqF (A : Obj) : Form := joinF A A uniqTestF .id

theorem uniqViol_derivable (A : Obj) : ∀ P, uniqViol A P = apply (uniqF A) P := by
  intro P
  cases P with
  | atom s => rfl
  | num n => rfl
  | seq fs =>
    simp only [uniqViol, uniqF, apply_joinF]
    congr 1
    apply flatMap_congr'
    intro a _
    have hf : ((ofType A fs).filter fun b => decide (r1 a = r1 b ∧ r2 a ≠ r2 b))
        = (ofType A fs).filter fun b => decide (apply uniqTestF (.seq [a, b]) = T) := by
      apply List.filter_congr
      intro b _
      simp only [uniqTestF, andF_T, notF_T, eqOf_T, at', apply_comp, apply_sel, apply_sel1, apply_sel2]
      rfl
    rw [hf]
    rfl

/-! Component 4: the caller's links, the fact types of e's facts the caller is permitted to navigate. What a caller
may navigate is the schema's (a deontic rule over the caller), so the permitted list is given with the schema and the
test is a form built from it, never from the population. -/

def linksOf (perm : List Obj) (e : Obj) (P : Obj) : Obj :=
  match P with
  | .seq fs => .seq (((fs.filter fun f => decide (r1 f = e ∨ r2 f = e)).filter fun f => decide (ftOf f ∈ perm)).map ftOf)
  | _ => bot

/-- a fact's type is one of the list -/
def memF : List Obj → Form
  | [] => .const F
  | p :: ps => orF (eqOf (.sel 0) (.const p)) (memF ps)

theorem memF_T (perm : List Obj) (f : Obj) : apply (memF perm) f = T ↔ ftOf f ∈ perm := by
  induction perm with
  | nil => simp only [memF, apply_const, List.not_mem_nil, iff_false]; exact T_ne_F.symm
  | cons p ps ih => simp only [memF, orF_T, eqOf_T, apply_sel0, apply_const, ih, List.mem_cons]

def linksF (perm : List Obj) (e : Obj) : Form := .comp (.alpha (.sel 0)) (.comp (.filter (memF perm)) (.filter (mentionsF e)))

theorem linksOf_derivable (perm : List Obj) (e : Obj) : ∀ P, linksOf perm e P = apply (linksF perm e) P := by
  intro P
  cases P with
  | atom s => rfl
  | num n => rfl
  | seq fs =>
    simp only [linksOf, linksF, apply_comp, apply_filter, apply_alpha]
    have h₁ : (fs.filter fun f => decide (r1 f = e ∨ r2 f = e)) = fs.filter fun y => decide (apply (mentionsF e) y = T) := by
      apply List.filter_congr; intro f _; simp only [mentionsF_T]
    rw [h₁]
    congr 1
    have h₂ : ∀ l : List Obj, (l.filter fun f => decide (ftOf f ∈ perm)) = l.filter fun y => decide (apply (memF perm) y = T) := by
      intro l; apply List.filter_congr; intro f _; simp only [memF_T]
    rw [h₂]
    apply List.map_congr_left
    intro f _
    exact (apply_sel0 f).symm

/-! The representation, and Proposition 3. A schema here is its derivation rules, its uniqueness constraints and,
for each caller, the fact types the caller may navigate. -/

structure Schema where
  rules : List (Obj × Obj × Obj)
  uniques : List Obj
  permitted : Obj → List Obj

/-- the construction [f₁, …, fₙ] -/
def listF : List Form → Form
  | [] => nil
  | f :: fs => .apndl f (listF fs)

theorem apply_listF (fs : List Form) (x : Obj) : apply (listF fs) x = .seq (fs.map fun f => apply f x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [listF, apply, ih, List.map_cons]

def facts' : Obj → List Obj | .seq zs => zs | _ => []

theorem apply_concat_listF (fs : List Form) (x : Obj) :
    apply (.comp .concat (listF fs)) x = .seq (fs.flatMap fun f => facts' (apply f x)) := by
  simp only [apply_listF, apply, List.flatMap_map]
  rfl

/-- the derived facts of every rule, and the violations of every uniqueness constraint, each as one sequence -/
def derivedAll (S : Schema) (P : Obj) : Obj := .seq (S.rules.flatMap fun r => facts' (joinRule r.1 r.2.1 r.2.2 P))
def violationsAll (S : Schema) (P : Obj) : Obj := .seq (S.uniques.flatMap fun A => facts' (uniqViol A P))

structure Representation where
  selectors : Obj
  derived : Obj
  violations : Obj
  links : Obj

/-- repr(e) for the caller c, each component defined directly over the population -/
def repr (S : Schema) (e c : Obj) (P : Obj) : Representation :=
  ⟨factsOf e P, derivedAll S P, violationsAll S P, linksOf (S.permitted c) e P⟩

/-- The forms of the four components, built from the schema, the entity and the caller alone. -/
def reprForms (S : Schema) (e c : Obj) : Form × Form × Form × Form :=
  (.filter (mentionsF e),
   .comp .concat (listF (S.rules.map fun r => ruleF r.1 r.2.1 r.2.2)),
   .comp .concat (listF (S.uniques.map uniqF)),
   linksF (S.permitted c) e)

def applyForms (φ : Form × Form × Form × Form) (P : Obj) : Representation :=
  ⟨apply φ.1 P, apply φ.2.1 P, apply φ.2.2.1 P, apply φ.2.2.2 P⟩

/-- **Proposition 3 (Derivability).** Every component of repr(e) for the caller c is (rho f):P, for forms f fixed
by the schema, the entity and the caller, the same forms for every population. -/
theorem derivability (S : Schema) (e c : Obj) : ∀ P, repr S e c P = applyForms (reprForms S e c) P := by
  intro P
  simp only [repr, applyForms, reprForms]
  have hsel : factsOf e P = apply (.filter (mentionsF e)) P := by
    cases P with
    | atom s => rfl
    | num n => rfl
    | seq fs =>
      simp only [factsOf, apply_filter]
      congr 1
      apply List.filter_congr
      intro f _
      simp only [mentionsF_T]
  have hder : derivedAll S P = apply (.comp .concat (listF (S.rules.map fun r => ruleF r.1 r.2.1 r.2.2))) P := by
    rw [apply_concat_listF, derivedAll, List.flatMap_map]
    congr 1
    apply flatMap_congr'
    intro r _
    rw [joinRule_derivable]
  have hvio : violationsAll S P = apply (.comp .concat (listF (S.uniques.map uniqF))) P := by
    rw [apply_concat_listF, violationsAll, List.flatMap_map]
    congr 1
    apply flatMap_congr'
    intro A _
    rw [uniqViol_derivable]
  rw [hsel, hder, hvio, linksOf_derivable]

/-- The forms are a function of the schema, the entity and the caller: one population's answer is never read to
choose them (the statement above quantifies P after the forms are fixed). -/
theorem derivability_exists (S : Schema) (e c : Obj) :
    ∃ φ : Form × Form × Form × Form, ∀ P, repr S e c P = applyForms φ P :=
  ⟨reprForms S e c, derivability S e c⟩

/-! **Corollary 4 (Application-policy representability), for authorization and validation.** An authorization
decided by a rule over represented facts is a derived fact, so a rho-application by Proposition 3; validation is
the violations component. (Rate limits, as cardinality constraints over timestamped facts, and transformations are
not modeled in this file.) -/

/-- "a User may access a Domain iff the User belongs to an Organization that manages it" -/
def mayAccess : Obj × Obj × Obj := (.atom "may access", .atom "belongs to", .atom "manages")

theorem authorization_derivable :
    ∃ φ : Form, ∀ P, joinRule mayAccess.1 mayAccess.2.1 mayAccess.2.2 P = apply φ P :=
  ⟨ruleF mayAccess.1 mayAccess.2.1 mayAccess.2.2, joinRule_derivable _ _ _⟩

/-- the rule decides as it reads: a User who belongs to an Organization that manages a Domain may access it -/
example :
    joinRule mayAccess.1 mayAccess.2.1 mayAccess.2.2
      (.seq [.seq [.atom "belongs to", .atom "ann", .atom "acme"],
             .seq [.atom "manages", .atom "acme", .atom "acme.example"],
             .seq [.atom "manages", .atom "other", .atom "other.example"]])
      = .seq [.seq [.atom "may access", .atom "ann", .atom "acme.example"]] := by
  decide

/-! **Corollary 5 (Subscription representation).** An external event enters as a fact (enter, the store ↓ adds to
the population), and a subscriber is the representation's forms awaiting the next population: the same forms answer
the representation after any facts have entered, whatever entered them. -/

def enter (x : Obj) (P : Obj) : Obj := .seq (facts' P ++ [x])

theorem subscription (S : Schema) (e c : Obj) :
    ∃ φ : Form × Form × Form × Form, ∀ P (xs : List Obj),
      repr S e c (xs.foldl (fun Q x => enter x Q) P) = applyForms φ (xs.foldl (fun Q x => enter x Q) P) :=
  ⟨reprForms S e c, fun _ _ => derivability S e c _⟩

/-! **Corollary 4, rate limits.** A rate limit is a cardinality constraint over timestamped request facts. A request
is <req, caller, time>, the time a number. The policy allows each caller at most k requests in the window
[lo, hi); every request in the window whose caller made more than k there is a violation, reported as
<caller, time>. The constraint is defined directly over the facts and is one form fixed by the policy (Backus's
length and a comparison of numbers count and compare). -/

theorem bot_ne_T : bot ≠ T := by
  intro h
  injection h with h
  exact absurd h (by decide)

theorem lt_T (a b : Nat) : apply .lt (.seq [.num a, .num b]) = T ↔ a < b := by
  show (if a < b then T else F) = T ↔ a < b
  split <;> simp_all [T_ne_F.symm]

/-- a request's time lies in [lo, hi) -/
def inWinB (lo hi : Nat) (r : Obj) : Bool :=
  match r2 r with
  | .num t => decide (lo ≤ t) && decide (t < hi)
  | _ => false

def winTestF (lo hi : Nat) : Form :=
  andF (notF (.comp .lt (pair (.sel 2) (.const (.num lo))))) (.comp .lt (pair (.sel 2) (.const (.num hi))))

theorem winTestF_T (lo hi : Nat) (r : Obj) : apply (winTestF lo hi) r = T ↔ inWinB lo hi r = true := by
  simp only [winTestF, andF_T, notF_T, apply_comp, apply_pair, apply_sel2, apply_const, inWinB]
  cases r2 r with
  | num t => simp only [lt_T, Bool.and_eq_true, decide_eq_true_eq, Nat.not_lt]
  | atom s =>
    constructor
    · intro h; exact absurd h.2 bot_ne_T
    · intro h; cases h
  | seq xs =>
    constructor
    · intro h; exact absurd h.2 bot_ne_T
    · intro h; cases h

/-- the requests in the window -/
def windowed (req : Obj) (lo hi : Nat) (fs : List Obj) : List Obj := (ofType req fs).filter fun r => inWinB lo hi r

def wsF (req : Obj) (lo hi : Nat) : Form := .comp (.filter (winTestF lo hi)) (ofTypeF req)

theorem apply_wsF (req : Obj) (lo hi : Nat) (fs : List Obj) :
    apply (wsF req lo hi) (.seq fs) = .seq (windowed req lo hi fs) := by
  simp only [wsF, apply_comp, apply_ofTypeF, apply_filter, windowed]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [winTestF_T]
  cases inWinB lo hi r <;> rfl

/-- on <r, ws>: how many requests of ws are by r's caller -/
def callerEqF : Form := eqOf (at' 0 (.sel 1)) (at' 1 (.sel 1))
def countF : Form := .comp .length (.comp (.filter callerEqF) .distl)

theorem apply_countF (r : Obj) (ws : List Obj) :
    apply countF (.seq [r, .seq ws]) = .num (ws.filter fun s => decide (r1 s = r1 r)).length := by
  show apply .length (apply (.filter callerEqF) (.seq (ws.map fun s => .seq [r, s]))) = _
  rw [apply_filter, List.filter_map]
  show Obj.num _ = _
  rw [List.length_map]
  congr 2
  apply List.filter_congr
  intro s _
  simp only [Function.comp, callerEqF, eqOf_T, at', apply_comp, apply_sel, apply_sel1]
  simp only [List.getD_cons_zero, List.getD_cons_succ, eq_comm]

def offTestF (k : Nat) : Form := .comp .lt (pair (.const (.num k)) countF)

theorem offTestF_T (k : Nat) (r : Obj) (ws : List Obj) :
    apply (offTestF k) (.seq [r, .seq ws]) = T ↔ k < (ws.filter fun s => decide (r1 s = r1 r)).length := by
  simp only [offTestF, apply_comp, apply_pair, apply_const, apply_countF, lt_T]

def rateMakeF : Form := pair (at' 0 (.sel 1)) (at' 0 (.sel 2))
def rateF (req : Obj) (k lo hi : Nat) : Form :=
  .comp (.alpha rateMakeF) (.comp (.filter (offTestF k)) (.comp .distr (pair (wsF req lo hi) (wsF req lo hi))))

def rateViol (req : Obj) (k lo hi : Nat) (P : Obj) : Obj :=
  match P with
  | .seq fs =>
    let ws := windowed req lo hi fs
    .seq ((ws.filter fun r => decide (k < (ws.filter fun s => decide (r1 s = r1 r)).length)).map fun r => .seq [r1 r, r2 r])
  | _ => bot

theorem rateViol_derivable (req : Obj) (k lo hi : Nat) : ∀ P, rateViol req k lo hi P = apply (rateF req k lo hi) P := by
  intro P
  cases P with
  | atom s => rfl
  | num n => rfl
  | seq fs =>
    simp only [rateViol, rateF, apply_comp, apply_pair, apply_wsF]
    generalize windowed req lo hi fs = ws
    show _ = apply (.alpha rateMakeF) (apply (.filter (offTestF k)) (.seq (ws.map fun r => .seq [r, .seq ws])))
    rw [apply_filter, List.filter_map, apply_alpha, List.map_map]
    show _ = Obj.seq _
    congr 1
    have hf : (ws.filter fun r => decide (k < (ws.filter fun s => decide (r1 s = r1 r)).length))
        = ws.filter ((fun y => decide (apply (offTestF k) y = T)) ∘ fun r => .seq [r, .seq ws]) := by
      apply List.filter_congr
      intro r _
      simp only [Function.comp, offTestF_T]
    rw [hf]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, rateMakeF, apply_pair, at', apply_comp, apply_sel, List.getD_cons_zero, apply_sel1,
      apply_sel2]

/-- the policy decides as it reads: two requests allowed in the window, the caller who made three is reported at
each of them, the request outside the window is not counted -/
example :
    rateViol (.atom "req") 2 10 20
      (.seq [.seq [.atom "req", .atom "ann", .num 11], .seq [.atom "req", .atom "ann", .num 12],
             .seq [.atom "req", .atom "ann", .num 13], .seq [.atom "req", .atom "bob", .num 14],
             .seq [.atom "req", .atom "bob", .num 25]])
      = .seq [.seq [.atom "ann", .num 11], .seq [.atom "ann", .num 12], .seq [.atom "ann", .num 13]] := by
  decide

/-! **Corollary 4, transformations.** A transformation is composition: a form applied after a derivable component is
derivable, by the composed form. -/

theorem transform_derivable {κ : Obj → Obj} (h : ∃ f, ∀ P, κ P = apply f P) (g : Form) :
    ∃ f', ∀ P, apply g (κ P) = apply f' P := by
  obtain ⟨f, hf⟩ := h
  exact ⟨.comp g f, fun P => by rw [hf]; rfl⟩

/-! **Corollary 6 (Closure under admitted extension).** A schema extension adds rules, constraints and permissions
(Δ). The evaluator, `apply`, takes no schema, so no extension changes it; only the forms built from the schema
change. Three things are proved:
- Proposition 3 holds over the extended schema, by the same construction.
- Extension preserves the interpretation of existing declarations: the derived facts and violations of the extended
  schema are the old ones followed by the new ones, and every link the caller had remains.
- Admission is a create step under the extended schema: an extension is admitted only where the current population
  violates none of its new constraints, and then no violation is added; one the population violates is refused.
(Removal and reinterpretation, which need a migration, are outside the corollary and outside this file. The graph
hypotheses of Corollary 1 are decided over any schema, so they are rechecked for the extended one by the same
functions: Finiteness.stratifiedB_iff and acyclicValuesB_iff are stated for every schema.) -/

def extend (S Δ : Schema) : Schema :=
  ⟨S.rules ++ Δ.rules, S.uniques ++ Δ.uniques, fun c => S.permitted c ++ Δ.permitted c⟩

theorem closure_derivability (S Δ : Schema) (e c : Obj) :
    ∀ P, repr (extend S Δ) e c P = applyForms (reprForms (extend S Δ) e c) P :=
  derivability (extend S Δ) e c

theorem extend_derived (S Δ : Schema) (P : Obj) :
    derivedAll (extend S Δ) P = .seq (facts' (derivedAll S P) ++ facts' (derivedAll Δ P)) := by
  simp only [derivedAll, extend, List.flatMap_append, facts']

theorem extend_violations (S Δ : Schema) (P : Obj) :
    violationsAll (extend S Δ) P = .seq (facts' (violationsAll S P) ++ facts' (violationsAll Δ P)) := by
  simp only [violationsAll, extend, List.flatMap_append, facts']

theorem extend_keeps_links (S Δ : Schema) (e c P x : Obj) (h : x ∈ facts' (linksOf (S.permitted c) e P)) :
    x ∈ facts' (linksOf ((extend S Δ).permitted c) e P) := by
  cases P with
  | atom s => simp [linksOf, facts', bot] at h
  | num n => simp [linksOf, facts', bot] at h
  | seq fs =>
    simp only [linksOf, facts', extend, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_append] at h ⊢
    obtain ⟨f, ⟨hm, hp⟩, hx⟩ := h
    exact ⟨f, ⟨hm, Or.inl hp⟩, hx⟩

/-- admission of an extension against the current population: refused where its new constraints are violated -/
def admitExt (S Δ : Schema) (P : Obj) : Option Schema :=
  if violationsAll Δ P = .seq [] then some (extend S Δ) else none

theorem admit_refuses (S Δ : Schema) (P : Obj) : admitExt S Δ P = none ↔ violationsAll Δ P ≠ .seq [] := by
  unfold admitExt
  split <;> simp_all

theorem admit_adds_no_violation (S Δ : Schema) (P : Obj) (S' : Schema) (h : admitExt S Δ P = some S') :
    S' = extend S Δ ∧ violationsAll S' P = violationsAll S P := by
  unfold admitExt at h
  split at h
  · rename_i hv
    injection h with h
    subst h
    refine ⟨rfl, ?_⟩
    rw [extend_violations, hv]
    simp only [facts', List.append_nil, violationsAll]
  · cases h

end Derivability
