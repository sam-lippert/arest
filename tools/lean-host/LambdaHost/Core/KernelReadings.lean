import Lean.Environment
import LambdaHost.Core.TheoremReadings
import LambdaHost.SemanticRoundTrip

/-!
The meaning of the theorem readings after references have been resolved.
The same predicate phrases and role orders are used in TheoremReadings.
Here the role players are typed. A binder distance is relative to the body
in which it occurs. A referenced name has no presumed ORM classification.
-/
namespace Core.KernelReadings
open Lean
open TheoremReadings (Form phrase identify)

inductive Field where
  | name (n : Name)
  | names (ns : List Name)
  | levels (us : List Level)
  | number (i : Nat)
  | text (s : String)
  | style (b : BinderInfo)
  | flag (v : Bool)
  | metadata (m : MData)

/-- The subject of each clause is the value it describes. Its remaining
roles contain either literal fields or other resolved readings. -/
inductive Reading where
  | literal (field : Field)
  | clause (r : Verbalization.BReading) (roles : List Reading)

def clause (f : Form) := Reading.clause (phrase f)

inductive Value where
  | literal (field : Field)
  | term (e : Expr)
  | theoremValue (d : TheoremVal)
  | invalid

/-- Interpret the roles. In particular the type of an equality follows
both operands in English and precedes them in Lean. -/
def assemble : Form → List Value → Value
  | .theoremBody, [.literal (.name n), .term s, .term p, .literal (.names us), .literal (.names group)] =>
    .theoremValue { name := n, levelParams := us, type := s, value := p, all := group }
  | .constant, [.literal (.name n), .literal (.levels us)] => .term (.const n us)
  | .sort, [.literal (.levels [u])] => .term (.sort u)
  | .natural, [.literal (.number n)] => .term (.lit (.natVal n))
  | .string, [.literal (.text s)] => .term (.lit (.strVal s))
  | .bound, [.literal (.number n)] => .term (.bvar n)
  | .free, [.literal (.name n)] => .term (.fvar ⟨n⟩)
  | .mvar, [.literal (.name n)] => .term (.mvar ⟨n⟩)
  | .application, [.term f, .term a] => .term (.app f a)
  | .forallE, [.literal (.name n), .term t, .term b, .literal (.style bi)] => .term (.forallE n t b bi)
  | .lambda, [.literal (.name n), .term t, .term b, .literal (.style bi)] => .term (.lam n t b bi)
  | .letE, [.literal (.name n), .term t, .term v, .term b, .literal (.flag d)] => .term (.letE n t v b d)
  | .projection, [.literal (.number i), .literal (.name n), .term e] => .term (.proj n i e)
  | .annotation, [.term e, .literal (.metadata m)] => .term (.mdata m e)
  | .conjunction, [.term a, .term b] => .term (mkApp2 (mkConst ``And) a b)
  | .disjunction, [.term a, .term b] => .term (mkApp2 (mkConst ``Or) a b)
  | .equivalence, [.term a, .term b] => .term (mkApp2 (mkConst ``Iff) a b)
  | .negation, [.term a] => .term (mkApp (mkConst ``Not) a)
  | .equality, [.term a, .term b, .term t, .literal (.levels us)] => .term (mkApp3 (mkConst ``Eq us) t a b)
  | .inequality, [.term a, .term b, .term t, .literal (.levels us)] => .term (mkApp3 (mkConst ``Ne us) t a b)
  | .existential, [.term t, .term p, .literal (.levels us)] => .term (mkApp2 (mkConst ``Exists us) t p)
  | _, _ => .invalid

def interpret : Reading → Value
  | .literal v => .literal v
  | .clause r args =>
    match identify r with
    | some f => assemble f (args.map interpret)
    | none => .invalid

def express : Expr → Reading
  | .app (.app (.const ``And []) a) b => clause .conjunction [express a, express b]
  | .app (.app (.const ``Or []) a) b => clause .disjunction [express a, express b]
  | .app (.app (.const ``Iff []) a) b => clause .equivalence [express a, express b]
  | .app (.const ``Not []) a => clause .negation [express a]
  | .app (.app (.app (.const ``Eq us) t) a) b =>
    clause .equality [express a, express b, express t, .literal (.levels us)]
  | .app (.app (.app (.const ``Ne us) t) a) b =>
    clause .inequality [express a, express b, express t, .literal (.levels us)]
  | .app (.app (.const ``Exists us) t) p => clause .existential [express t, express p, .literal (.levels us)]
  | .app f x => clause .application [express f, express x]
  | .const n us => clause .constant [.literal (.name n), .literal (.levels us)]
  | .sort u => clause .sort [.literal (.levels [u])]
  | .bvar i => clause .bound [.literal (.number i)]
  | .mvar i => clause .mvar [.literal (.name i.name)]
  | .fvar i => clause .free [.literal (.name i.name)]
  | .lit (.natVal n) => clause .natural [.literal (.number n)]
  | .lit (.strVal s) => clause .string [.literal (.text s)]
  | .forallE n t b bi => clause .forallE [.literal (.name n), express t, express b, .literal (.style bi)]
  | .lam n t b bi => clause .lambda [.literal (.name n), express t, express b, .literal (.style bi)]
  | .letE n t v b d => clause .letE [.literal (.name n), express t, express v, express b, .literal (.flag d)]
  | .proj n i e => clause .projection [.literal (.number i), .literal (.name n), express e]
  | .mdata m e => clause .annotation [express e, .literal (.metadata m)]

theorem interpreted (f : Form) (args : List Reading) :
    interpret (clause f args) = assemble f (args.map interpret) := by
  simp only [clause, interpret, (TheoremReadings.known f).1]

theorem literal (v : Field) : interpret (.literal v) = .literal v := by rw [interpret]

set_option maxHeartbeats 2000000 in
theorem complete (e : Expr) : interpret (express e) = .term e := by
  fun_induction express e <;>
    simp only [interpreted, literal, List.map_cons, List.map_nil, *] <;> rfl

def say (t : TheoremVal) : Reading :=
  clause .theoremBody [.literal (.name t.name), express t.type, express t.value,
    .literal (.names t.levelParams), .literal (.names t.all)]

def read (s : Reading) : Option TheoremVal :=
  match interpret s with
  | .theoremValue t => some t
  | _ => none

theorem restore (t : TheoremVal) : read (say t) = some t := by
  simp only [read, say, interpreted, literal, List.map_cons, List.map_nil, complete]
  rfl

/-- Interpret the proof alone. No statement, theorem name or reference
to the original declaration is an argument to the kernel type inference. -/
def infer (env : Environment) (proof : Reading) : Option Expr :=
  match interpret proof with
  | .term p => (Kernel.check env {} p).toOption
  | _ => none

theorem independent (env : Environment) (p : Expr) :
    infer env (express p) = (Kernel.check env {} p).toOption := by
  rw [infer, complete]

/-- The specification relates a canonical document to the declarations
that would produce it, independently of the reader. Preserve *every*
observation of a declaration, not just the truth of a closed proposition.
In particular the two roots, their binding and each proof step are observable. -/
def source (s : Reading) (observe : TheoremVal → Prop) : Prop :=
  ∃ original, say original = s ∧ observe original

def target (t : TheoremVal) (observe : TheoremVal → Prop) : Prop := observe t

def admitted (s : Reading) : Prop := ∃ original, say original = s

theorem correspondence : Verbalization.SemanticRoundTrip read say admitted
    (fun _ => True) source target := by
  constructor
  · rintro _ ⟨original, rfl⟩
    refine ⟨original, restore original, trivial, ?_⟩
    funext observe
    apply propext
    constructor
    · rintro ⟨other, h, ho⟩
      have eq := congrArg read h
      rw [restore, restore] at eq
      exact Option.some.inj eq ▸ ho
    · exact fun h => ⟨original, rfl, h⟩
  · exact fun t _ => ⟨⟨t, rfl⟩, restore t⟩

structure Correct : Prop where
  general : Verbalization.SemanticRoundTrip.Correct
  expressions : ∀ e, interpret (express e) = .term e
  declarations : Verbalization.SemanticRoundTrip read say admitted (fun _ => True) source target
  proofs : ∀ env p, infer env (express p) = (Kernel.check env {} p).toOption
  population : ∀ ds : List TheoremVal, (ds.map say).mapM read = some ds ∧
    (ds.map say).map source = ds.map target

theorem correct : Correct :=
  ⟨Verbalization.SemanticRoundTrip.correct, complete, correspondence, independent,
    fun ds => correspondence.corpus ds (by simp)⟩

end Core.KernelReadings
