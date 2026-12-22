import LambdaHost.Core.ReplayInputs
import LambdaHost.Core.KernelSeed
import LambdaHost.Core.KernelClosure
import LambdaHost.Core.KernelLoader
import LambdaHost.Core.DomainMeaning
import LambdaHost.Core.ProgramReadings
import LambdaHost.Core.Publication
import LambdaHost.Core.Presentation

/-!
One population supplies the seed and the executable design. A caller
reopening it supplies neither a schema nor any registered effects.
When the declarations came from reviewed readings, the design also
determines the abstract view of the population the program returned.
-/
namespace Core.Microkernel
open Mu Algebra

/-- Evaluate the installed schema, including participation and choice
constraints introduced when readings are published. -/
def outcome (s : CSchema) (P I : List Fact) : List Fact × Bool :=
  let candidate := modelSpec s (entered s.lv (P ++ I))
  if validSpec s candidate then (candidate, true) else (P, false)

theorem plain (ds : Surface.Design) (P I : List Fact) :
    outcome (schemaOf ds) P I = Surface.step ds P I := rfl

/-- The same finite fuel suffices for every registration table, for
this particular write. No uniform latency bound is assumed. -/
def Runs (s : CSchema) (P I : List Fact) : Prop :=
  let result := outcome s P I
  ∃ n, ∀ m ≥ n, ∀ reg : Reg,
    den dedupTable reg m (createWV s) (Obj.q [popObj P, popObj I]).toV =
      some (Obj.q [popObj result.1, tv result.2]).toV

structure Ready (p : List Fact) (s : CSchema) : Prop where
  seedRun : KernelLoader.load givenFuel p = some metaSchema
  witness : KernelSeed.Fixed p metaSchema
  admitted : readC? (describeC s) = some s
  closed : KernelClosure.PureCode (createWV s)
  writes : ∀ P I, PosOn s.mcPos (P ++ I) →
    VerdictsFit s (modelSpec s (entered s.lv (P ++ I))) →
    answersSpec s (entered s.lv (P ++ I)) = true → Runs s P I

theorem ready {p : List Fact} {model : Bootstrap.Model} {s : CSchema}
    (h : Bootstrap.replay p = .ok (model, s)) : Ready p s := by
  have adm := Bootstrap.replay_admitted h
  have run := KernelSeed.replay_seed h
  refine ⟨(KernelLoader.exact_read givenFuel p).trans run, KernelSeed.fixed (KernelCompiler.sound run), adm,
    KernelClosure.createWV_closed s, ?_⟩
  intro P I pos fit agg
  have execution := createW_lambda (fun _ => none) s (readC?_sound adm).2.2 P I pos fit agg
  have same : createWSpec s P I = .q [popObj (outcome s P I).1, tv (outcome s P I).2] := by
    unfold createWSpec outcome
    dsimp only
    split <;> rfl
  rw [same] at execution
  obtain ⟨n, hn⟩ := (Den_eq_some _ _).mp execution
  exact ⟨n, fun _ hm reg => den_le _ reg hm (toOption_eq_some.mpr
    (ev_reg _ reg n _ _ _ (toOption_eq_some.mp hn)))⟩

/-- A view of the actual output, also on rejection. A transition is
visible exactly when navigation offers it to this caller. -/
def Displayed (ds : Surface.Design) (s : CSchema) (P I : List Fact) (q : Surface.Request) : Prop :=
  let M := (outcome s P I).1
  let v := Surface.present ds M q
  Runs s P I ∧ SchemaView.Valid ds ∧ Surface.presentable ds M q v ∧
    ∀ l, Surface.shown v (.transition l) ↔
      l ∈ navigate q.machine (!(designRows M).isEmpty) M q.caller q.entity

structure Published (ds : Surface.Design) (b : Bootstrap.Result) (p : List Fact) : Prop where
  read : Bootstrap.replay p = .ok (b.model, b.program)
  exactProgram : b.program = Bootstrap.withParticipation ds (schemaOf ds, shortHeads ds)
  loaded : Ready p b.program
  design : ∀ sg, DomainMeaning.audit sg ds b.model → DomainMeaning.Covered sg ds b.model
  view : ∀ P I (q : Surface.Request), PosOn b.program.mcPos (P ++ I) →
    VerdictsFit b.program (modelSpec b.program (entered b.program.lv (P ++ I))) →
    answersSpec b.program (entered b.program.lv (P ++ I)) = true →
    q.profile.hit ≤ q.width → Displayed ds b.program P I q

theorem published {ds : Surface.Design} {stored : List Verbalization.BReading}
    {b : Bootstrap.Result} {p : List Fact}
    (h : Bootstrap.fromReadings ds (compileFast ds) stored = .ok (some b))
    (hp : p.Perm (Bootstrap.declarations b.facts)) : Published ds b p := by
  obtain ⟨read, eq, _⟩ := Bootstrap.fromReadings_replay h hp
  rw [← eq] at read
  have loaded := ready read
  refine ⟨read, eq, loaded, fun _ a => DomainMeaning.covered a, ?_⟩
  intro P I q pos fit agg width
  exact ⟨loaded.writes P I pos fit agg, SchemaView.correct ds, Surface.generate ds _ q width,
    Surface.transitions ds _ q⟩

open KernelCompiler in
structure Correct : Prop where
  document : ProgramReadings.Correct
  service : Publication.Correct
  selfDescription : KernelSeed.Correct
  basis : KernelClosure.Correct
  loader : KernelLoader.Correct
  composition : ∀ {defs}, Base defs → ∀ {reg c args body},
    Den defs reg c args = some body → ∀ x, Den defs reg (instruction c args) x = Den defs reg body x
  compilerClosed : KernelClosure.accepts ["apndl", "concat"] compiler
  checkerClosed : ∀ ft ks, KernelClosure.accepts KernelClosure.seedBasis (compileUC ft ks)
  generates : ∀ ft ks, (evF compiler (payload ft ks)).map Obj.toV = some (compileUC ft ks).toV
  produces : ∀ {defs}, CoreDefs defs → ∀ reg ft ks,
    Den defs reg compiler.toV (payload ft ks).toV = some (compileUC ft ks).toV
  replacesNative : ∀ P ft ks, (∀ k ∈ ks, Arity P ft k) → ∀ reg,
    Den dedupTable reg (call ft ks) (popObj P).toV =
      (rho dSeed (ucObj ft ks) (popObj P)).map Obj.toV
  faithful : ∀ {fuel P s}, boot fuel P = some s → bootstrap P = some s
  complete : ∀ P, shaped (reflect P) = true → ∃ n, ∀ m ≥ n, boot m P = bootstrap P
  sufficient : ∃ n, ∀ m ≥ n, ∀ P : List Fact, P.Perm seed → boot m P = some metaSchema
  invariant : ∀ fuel {P Q : List Fact}, P.Perm Q → boot fuel P = boot fuel Q
  storage : ∀ {p ids a b}, (a,b) ∈ Bootstrap.storageParents p ids ↔ (a,b) ∈ ids ∧
    [Bootstrap.subName (" ".intercalate a) (" ".intercalate b), "Separate"] ∉ ofType p Bootstrap.absorption
  input : ∀ {m s k n}, (k,n) ∈ Serve.inputPlaces m s →
    (m.modes.lookup k).any (["fully-derived", "derived-and-stored"].contains ·) = false
  trigger : ∀ {mapping fts places st column}, Serve.triggerColumn mapping fts places st = some column →
    ∃ ns, fts.lookup st.k = some ns ∧ st.pos > 0 ∧ st.pos ≤ ns.length ∧ (st.k, ns.length) ∈ places
  reopen : ∀ {p model s}, Bootstrap.replay p = .ok (model, s) → Ready p s
  step : ∀ ds P I, outcome (schemaOf ds) P I = Surface.step ds P I
  publication : ∀ {ds stored b p},
    Bootstrap.fromReadings ds (compileFast ds) stored = .ok (some b) →
    List.Perm p (Bootstrap.declarations b.facts) → Published ds b p

theorem correct : Correct :=
  ⟨ProgramReadings.correct, Publication.correct, KernelSeed.correct, KernelClosure.correct, KernelLoader.correct, KernelCompiler.dispatch,
    by decide, KernelClosure.uc_basis,
    KernelCompiler.generated, KernelCompiler.compiled, KernelCompiler.replaces,
    KernelCompiler.sound, KernelCompiler.eventual, KernelCompiler.sufficient,
    KernelCompiler.boot_perm, Bootstrap.storageParent_iff, Serve.inputPlace_mode,
    Serve.triggerColumn_input, ready, plain, published⟩

end Core.Microkernel
