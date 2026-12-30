import LambdaHost.Core.Install
import LambdaHost.Core.SurfacePlan
import LambdaHost.Core.Actor

/-! # The facts that no definition is made from

An app's definitions are made from its schema and from some of the facts its readings say: of its machines, its calls,
its pages and its grants. The rest are loose. They are the app's own facts, and what its readings say to a judge of a
rule that no constraint of the schema states. One definition holds them, the one that says them to a new store, and
whoever forms another is not given them (Census). So where the readings differ from those of the compile before in loose
facts alone, every other definition is what it was, and the change of the store is those facts, entered and withdrawn by
the rules it has already: no table, rule or constraint is another (ofFacts). -/

namespace Core.Loose
open Verbalization (Words)

/-- The fact types of the libraries whose facts a definition is made from. Every fact type the metamodel declares is
taken for one of these, but for what is said of a rule for a judge (ofRule). -/
def heeded : List String := SurfacePlan.relations ++ SurfacePlan.fields ++
  ["AppAnswersAuthorizationWithFactType", "AppHasNavigableDomain", "AppHasPackageDirectory", "AppHasServingStatus",
   "AppHasStoreDirectory", "AppIsServedAtURL", "AppListsObjectType", "AppListsObjectTypeInPosition", "CompletionHasInputText",
   "CompletionHasOutputText", "CompletionOccurredAtTimestamp", "DomainHasDescription",
   "OrganizationIsAuthorizedForPermissionOnFunction", "SQLDialectMapsSQLValueTypeToSQLType",
   "SQLDialectTakesSQLFeature", "TransitionHasEventLabel"]

/-- What is said of a rule for a judge: its text, its type, its modality and the roles it is about. -/
def ofRule : List String := ["ConstraintHasText", classified, modality, spans]

/-- The constraints that the readings state in facts and a definition is made from: those that only the writer fills a
role of (Actor.rolesOf). -/
def signed (said : List Fact) : Std.HashSet String :=
  Std.HashSet.ofList ((ofType said classified).filterMap fun
    | [c, t] => if t == Actor.kind then some c else none
    | _ => none)

/-- Whether a fact that an app's readings say is loose, by the fact types the metamodel declares, the constraints signed
says and the object types whose instances are fact types. A constraint of the schema has a name with a stop in it
(Bootstrap), which no rule for a judge has. A value of the .env is a mask here, and a definition unmasks it. A player
said more specifically than its role declares is filed under that type too, and a fact type is referred to in any of its
readings: both are read with the schema. -/
def isLoose (metamodel signed : String → Bool) (named : Words → Bool) (declared said : List Words) (f : Fact) : Bool :=
  (if ofRule.contains f.1 then f.2.head?.any fun c => !c.contains '.' && !signed c
    else !metamodel f.1 && !heeded.contains f.1) &&
  declared == said && !declared.any named && !f.2.any fun v => (v.splitOn "⟦env:").length > 1

deriving instance Hashable for Verbalization.Quant, Verbalization.Ring, Verbalization.Holds, Verbalization.Deon,
  Verbalization.Fold, Verbalization.Q, Verbalization.Term, Verbalization.Atom, Verbalization.Obj

/-- The definition that says the loose facts to a new store. -/
def name : String := "app:loose"

/-- The change that enters and withdraws facts, and is no other. What is entered of a derived fact type is kept under
another name as well, given for each such fact type. A constraint is declared by such facts where a judge asks it. -/
def ofFacts (entered : List (String × String)) (before now : List Fact) : Serve.Install.Plan :=
  let key := fun (f : Fact) => f.1 ++ "\t" ++ f.2.headD ""
  let twins := fun (fs : List Fact) => fs ++ fs.filterMap fun f => (entered.lookup f.1).map (·, f.2)
  { adds := twins (Serve.Install.fresh key before now), drops := twins (Serve.Install.fresh key now before)
    unruled := Serve.Install.unruled before now }

/-- Such a change moves no fact type, so it is held to what makes a plan exact wherever the schema is the same. -/
theorem ofFacts_holds {o n : Serve.Install.Side} (h : o.S = n.S) (entered : List (String × String))
    (before now : List Fact) : Serve.Install.holdsB o n (ofFacts entered before now) = true := by
  have same {α : Type} [BEq α] [LawfulBEq α] (key : α → String) (xs : List α) : Serve.Install.fresh key xs xs = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => (Serve.Install.mem_fresh.mp hx).2 (Serve.Install.mem_fresh.mp hx).1
  simp [Serve.Install.holdsB, Serve.Install.alikeB, Serve.Install.apartB, ofFacts, h, same, Serve.Install.readBy,
    CSchema.only, readsOf]

end Core.Loose
