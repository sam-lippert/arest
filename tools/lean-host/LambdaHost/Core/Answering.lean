import LambdaHost.Core.AskStore
import LambdaHost.Core.WriteCommands
import LambdaHost.Core.SayAnswers
import LambdaHost.Core.CheckAnswers
import LambdaHost.Core.SubmitAnswers
import LambdaHost.Core.Standing
import LambdaHost.Core.Shown
import LambdaHost.Core.Replay
import LambdaHost.Core.Spoken
/-
WHAT AN APP'S COMMANDS ANSWER, in one place: of each command that reads the store, its rows (AskStore, SubjectReads,
ReadCommands), of each that writes, what it hands to the change it asks for (WriteCommands) and what a change sends to
the store (PutSteps), what a page shows a caller (Shown), which commands it offers (Menu) and what a caller of one
writes (SubmitAnswers), what validate finds (CheckAnswers), and how a fact is spoken (SayAnswers).
Each is said of the command as a host calls it, over ⟨database, caller, arguments⟩, under the mu, over any table that
serves the app, and of a store that answers its statements with the rows it holds.
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-- **query** answers what its recipe means (Ask.Query.rows) over what the store holds. -/
theorem query_run {defs : Defs} (hB : OnBase defs) (hs : defs["sqlite:query"]? = none) (reg : Reg)
    (T : List (String × Sql.Plan)) (hT : T.length < 2 ^ 62)
    (served : Reach.Stands defs reg "app:query" (Ask.queryF (Sql.keyed (T.map Sql.planO)))) (db caller : Obj)
        (q : Ask.Query)
    (deep : q.depth ≤ Ask.depth) (t : String → List Ask.Row) (stated : ∀ k ∈ q.names, (T.lookup k).isSome = true)
    (held : ∀ k ∈ q.names, Sql.asked reg db.toV (Sql.planAt T k).read = some (Ask.rowsO (t k)).toV)
    (once : ∀ k ∈ q.names, (t k).Nodup) {out : List Ask.Row} (means : q.rows (some ∘ t) = some out)
        (small : out.length < 2 ^ 62) (more : List Obj) :
    Ans defs reg queryF (.q [db, caller, .q (q.obj :: more)]) (Ask.rowsO (ddS out)) :=
  .comp hB.coreDefs (.pure (v := .q [db, q.obj]) hB.coreDefs rfl rfl)
    (.named rfl served (Ask.queryF_answers hB hs reg T hT db q deep t stated held once means small))

/-- **The commands a host lists.** -/
theorem tools_run {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg) {one many whole : List Obj}
    {quote : String → String} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
    {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
    (h : Answered defs reg one many whole quote db w O role all) {A : App} (asks : A.asksRoles one many = true)
    (served : List String) :
    Ans defs reg (toolsF served) db (.q (((rowsStore role all).role describedIn 0 served).map fun f => row f.2)) ∧
      ∀ vs, (describedIn, vs) ∈ (rowsStore role all).role describedIn 0 served ↔
        O (describedIn, vs) ∧ valueAt? (describedIn, vs) (some 0) ∈ served :=
  have ⟨_, _, h1, h2⟩ := asksRoles_tools asks
  ⟨toolsF_run hd hq h h1 h2 served, mem_tools h served⟩

/-- What is proved of the commands an app answers. -/
structure Answering (reg : Reg) : Prop where
  /-- the table a compile prints gives them what they ask, so that all that is taken as given is what SQLite answers -/
  served : Publication.Standing reg
  /-- the statements they ask the store by are those of the app's mapping -/
  store : Sql.Asks
  /-- and a write sends it each fact's own -/
  sent : Sql.Writes reg
  /-- query answers the rows its recipe means -/
  query : ∀ defs, type_of% (@query_run defs)
  /-- get answers the subject's facts, each fact type once -/
  get : ∀ defs, type_of% (@Subject.getF_run defs reg)
  /-- so that a row stands under a fact type exactly where a role of the subject answered it -/
  rows : type_of% @Subject.mem_together
  /-- ask answers the populations named that pass every test -/
  ask : ∀ defs, type_of% (@askF_run defs reg)
  /-- a host lists the commands served as the store describes them -/
  tools : ∀ defs, type_of% (@tools_run defs reg)
  /-- say speaks a row in each reading of its fact type, each value after the noun of its role -/
  say : ∀ defs, type_of% (@sayF_run defs reg)
  /-- and where a definition of its own holds the readings -/
  sayNamed : ∀ defs, type_of% (@sayNamed_run defs reg)
  /-- validate answers the constraints that the store violates, and the obligations it does not meet -/
  validate : ∀ defs, type_of% (@validateVerbF_run defs reg)
  /-- it names none exactly where the store has no violation -/
  valid : type_of% @checked_nil
  /-- a write runs only where the caller is the writer -/
  signed : ∀ defs, type_of% (@signedF_run defs reg)
  /-- assert adds the facts given and drops those given after them -/
  assert : ∀ defs, type_of% (@assertF_run defs reg)
  /-- create adds the row's facts, or that the instance is -/
  create : ∀ defs, type_of% (@createF_run defs reg)
  /-- the number that the store gives is the id of nothing there is -/
  fresh : type_of% @nextOf_fresh
  /-- replay states again the triggers that have moved none of the instances named, and no others -/
  replay : ∀ defs, type_of% (@replayF_run defs reg)
  waits : type_of% @mem_waiting
  /-- verbalize answers the sentence told of a constraint -/
  verbalize : type_of% @evF_verbalize
  /-- which is a sentence of the readings that gives it -/
  gives : type_of% @givenIn_gives
  /-- replace adds the row's facts and drops those the id had in their fact types -/
  replace : ∀ defs, type_of% (@replaceF_run defs reg)
  /-- retract drops the row's facts, or those of the entity -/
  retract : ∀ defs, type_of% (@retractF_run defs reg)
  /-- resource answers what stands at an address, as far as the store grants it to the caller -/
  opens : Commands.Opening reg
  /-- actions offers exactly the admissible Transitions -/
  offers : Commands.Offering reg
  /-- submit writes the one fact of the command that the representation offers now, or nothing -/
  submit : ∀ defs, type_of% (@submitF_run defs reg)
  /-- its answer is the representation read again, with what became of the submission -/
  replied : ∀ defs, type_of% (@replyF_run defs reg)
  /-- an edit adds what is new and drops what is gone -/
  edit : ∀ defs, type_of% (@editF_run defs reg)

theorem answering (reg : Reg) : Answering reg :=
  ⟨Publication.standing reg, Sql.asks, Sql.writes reg, fun defs => @query_run defs,
    fun defs => @Subject.getF_run defs reg, Subject.mem_together,
    fun defs => @askF_run defs reg, fun defs => @tools_run defs reg, fun defs => @sayF_run defs reg, fun defs => @sayNamed_run defs reg,
    fun defs => @validateVerbF_run defs reg, checked_nil, fun defs => @signedF_run defs reg,
    fun defs => @assertF_run defs reg, fun defs => @createF_run defs reg, @nextOf_fresh,
    fun defs => @replayF_run defs reg, @mem_waiting, @evF_verbalize, @givenIn_gives, fun defs => @replaceF_run defs reg,
    fun defs => @retractF_run defs reg, Commands.opening reg, Commands.offering reg, fun defs => @submitF_run defs reg,
    fun defs => @replyF_run defs reg, fun defs => @editF_run defs reg⟩

end Core.Serve
