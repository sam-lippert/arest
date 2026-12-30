import LambdaHost.Core.CallPlan

/- The step after a commit reads the obligations that commit left. A receipt is an ordinary
judged write. Internal filings use app:assert so recording the answer cannot send the call again.
A call that fails is made again as Core.Retry decides, where the store holds that its Function is
idempotent. One of which no attempt arrived was not made, and is owed still.

A host can stop while a call is out, and then nothing says whether it arrived. Where making the call at
any later time does what making it once does, the receipt follows the answer, and the next write makes the
call again. Any other call has its receipt first: a call that got no answer is not made a second time, and
the receipt is taken back where no attempt arrived. Of two hosts over one store, the one that writes the receipt
makes the call (Serve.claimF). An Idempotency-Key makes a call harmless to repeat only
for as long as its service keeps the key, so such a call has its receipt first as well. -/
namespace Core.Calls
open Core.Compare (eqF andF)
open Core.Fed (lit)

private def str (v : String) : Form := .const (.a v)
private def empty : Form := .const (.q [])
private def cat (xs : List Form) : Form := .comp (.prim "concat") (listF xs)
private def col (i j : Nat) : Form := .comp (.sel j) (.sel i)
private def query (sql : String) (args : List Form) : Form :=
  .comp (.prim "sqlite:query") (listF [.sel 1, str sql, listF args])

/-- A missing grant authorizes nothing. Look up the predicate and fact type together in the
committed population. An answer's projection does not confer permission to assert it. -/
private def permitted (m : Model) (fn k : String) : String :=
  match m.read "EventTypeCanBeCreatedByPredicate" with
  | none => "0"
  | some (sql, _) =>
    let names := k :: ((m.wording k).map wordsOf).toList
    s!"EXISTS (WITH grants(event, predicate) AS ({sql}) SELECT 1 FROM grants " ++
      s!"WHERE predicate = {lit fn} AND event IN ({", ".intercalate (names.map lit)}))"

/-- One statement per returned fact type. ?1 is the resolved subject, ?2 the answer.
A role the projection leaves open is bound to the subject. Each * iterates an array, a later
one within the member of the one before it, and the roles share them, so values from
different members can never be paired: the arrays of each path begin those of the longest. -/
private def projection (m : Model) (fn ft : String) (paths : List String) : Option String := do
  let document := Fed.doc.replace "?1" "?2"
  let steps := paths.map fun p => (p.splitOn ".*").dropLast
  let arrays := steps.foldl (fun a b => if b.length > a.length then b else a) []
  if !steps.all (·.isPrefixOf arrays) then none else
    let member := fun (i : Nat) =>
      s!"(CASE WHEN m{i}.type IN ('object','array') THEN m{i}.value ELSE json_quote(m{i}.value) END)"
    let within := fun (rest : String) => if rest.startsWith "." then Fed.tail1 rest else "$" ++ rest
    let each := arrays.mapIdx fun i a => match i with
      | 0 => s!"json_each({document}, {lit (Fed.jpath a)}) AS m0"
      | n + 1 => s!"json_each({member n}, {lit (Fed.jpath (within a))}) AS m{n + 1}"
    let source := if each.isEmpty then "(SELECT 1)" else ", ".intercalate each
    let exprs ← paths.mapM fun p => do
      if p.isEmpty then return "?1"
      match p.splitOn ".*" with
      | [_] => Fed.specAt (fun _ => "NULL") document p
      | parts => Fed.valueAt (member (parts.length - 2)) (within (parts.getLast?.getD ""))
    let cs := exprs.mapIdx fun i e => s!"{e} AS v{i}"
    let filled := exprs.mapIdx fun i _ => s!"v{i} IS NOT NULL"
    return s!"SELECT DISTINCT {lit ft}, p.* FROM (SELECT {", ".intercalate cs} FROM {source}) AS p " ++
      s!"WHERE {permitted m fn ft} AND {" AND ".intercalate filled} AND ?2 IS NOT NULL"

/-- ⟨db, entity, request row, answer⟩ to the facts the answer yields. -/
private def yieldsF (m : Model) (s : Spec) : Form :=
  cat (s.base.yields.filterMap fun (ft, paths) =>
    (projection m s.base.fn ft paths).map fun stmt => query stmt [col 3 3, col 4 2])

/-- ⟨db, entity, request row, answer⟩ to the facts accepted under the may-create ceiling.
A preview can name the success facts but has no answer to project. -/
private def resultsF (m : Model) (s : Spec) (preview : Bool) : Form :=
  let subject := col 3 3
  let declared := s.success.map fun (ft, n) =>
    let other := if n == 2 then ", " ++ lit s.federation else ""
    query s!"SELECT {lit ft}, ?1{other} WHERE {permitted m s.base.fn ft}" [subject]
  cat (declared ++ if preview then [] else [yieldsF m s])

private def putF (facts : Form) : Form :=
  .comp (.prim "app:assert") (listF [.sel 1, str "perform", listF [facts]])

/-- A successful response adds its permitted facts with the performed marker. Of a fact type that another
system alone gives, the answer replaces what was read before, as a page does (Fed.refreshF). A refused
projection cannot undo a call. Record the marker alone in that case and report the refusal. -/
private def receiptF (s : Spec) (kept : List Fed.Refresh) (facts : Form) : Form :=
  let marker := listF [listF [str performed, str s.base.fn, .sel 2]]
  let all := cat [marker, facts]
  let write := if kept.isEmpty then putF all else
    .comp (Fed.refreshF kept) (listF [.sel 1, str "perform", listF [all]])
  .comp (.cond (eqF (col 2 1) (str "committed")) (col 2 1)
    (listF [.sel 2, .comp (putF marker) (.sel 1)])) (.pair (.prim "id") write)

/-- ⟨db, ..⟩: whether the store holds that the Function is idempotent. -/
private def idempotentF (fn : String) (declared : List String) : Form :=
  let ft := "FunctionIsIdempotent"
  if !declared.contains ft then .const F else
    Fed.notF (.comp (.prim "null") (.comp (.prim "app:roles")
      (.pair (.sel 1) (.const (.q [.q [.q [.a ft, .n 1], .a fn]])))))

/-- ⟨db, ..⟩: whether making the call again at any later time does what making it once does. -/
private def lastingF (s : Spec) (declared : List String) : Form :=
  let keyed := (s.base.headers.map (·.1) ++ s.headerRoles.map (·.2.2)).any (·.toLower == "idempotency-key")
  if keyed then .const F else idempotentF s.base.fn declared

/-- ⟨db, entity, ..⟩: the receipt taken back, and the call owed again. -/
private def untakenF (s : Spec) : Form :=
  let fact := fun (k : String) => listF [str k, str s.base.fn, .sel 2]
  .comp (.prim "app:change") (listF [.sel 1, listF [fact owed], listF [fact performed]])

/-- ⟨db, entity, request row⟩ to a live call's entry. Only the registered fetch function
receives the sealed credential. Keep response bodies out of the log. A call that did not
arrive is refused with the reason, which leaves it owed. -/
private def liveF (m : Model) (s : Spec) (declared : List String) (kept : List Fed.Refresh) : Form :=
  let secret := Fed.heldF declared "DomainConnectsToFederationCarriesSecretReference" s.base.conn
  let cred := if s.base.cred.isEmpty then empty else listF (s.base.cred.map str ++ [secret])
  let status := col 4 1
  let ok := andF (.comp (.prim "gt") (.pair status (str "199")))
    (.comp (.prim "gt") (.pair (str "300") status))
  let record := .cond (Retry.arrivedF 5) (.comp (Fed.responseF s.base.fn declared) (.pair (.prim "id") (.sel 4))) empty
  let done := listF [str s.base.fn, .sel 2, .cond ok (str "sent") (str "failed"), status,
    receiptF s kept (.cond ok (resultsF m s false) empty), record]
  -- Retry's state to ⟨db, entity, request row, answer, kind⟩
  let flat := listF [col 1 1, col 1 2, col 1 3, .sel 2, .sel 3]
  let safe := idempotentF s.base.fn declared
  let unfilled := .comp (.cond ok (.comp (.prim "null") (yieldsF m s)) (.const F)) flat
  let rereads := if s.reread then Retry.rereads.map fun p => (Retry.rereadF safe unfilled, p) else []
  let unmade := listF [str s.base.fn, col 1 2, str "refused", col 2 2]
  let answered := fun (unmade : Form) => .comp (.cond (.sel 4) (.comp done flat) unmade)
    (Fed.triedF s.base.fetcher s.base.fn declared (.sel 1) (col 3 1) cred safe rereads)
  let marker := listF [listF [str performed, str s.base.fn, .sel 2]]
  let refused (why : String) := .comp (listF [str s.base.fn, .sel 2, str "refused", str why]) (.sel 1)
  -- over ⟨⟨db, entity, ..⟩, the claim's answer⟩, whose fourth member is what its program answered
  let first := .comp (.cond (eqF (col 2 1) (str "committed"))
      (.cond (eqF (.comp (.sel 1) (col 2 4)) (str "committed"))
        (.comp (answered (.comp (.sel 1) (.pair unmade (.comp (untakenF s) (.sel 1))))) (.sel 1))
        (refused "it is made already"))
      (refused "its receipt cannot be written"))
    (.pair (.prim "id") (.comp (.prim "app:claim") (listF [.sel 1, marker, empty])))
  let send := .cond (lastingF s declared) (answered unmade) first
  let refuse (why : String) := listF [str s.base.fn, .sel 2, str "refused", str why]
  if !s.base.registered then refuse "fetch is not registered"
  else if s.base.cred.isEmpty then send
  else .cond (.comp (.prim "member") (.pair secret (.const (.q [.a "#", .a ""]))))
    (refuse "missing Secret Reference") send

/-- ⟨db, entity, mode⟩ to one entry. A hole refuses before fetch and leaves the obligation open. -/
private def callF (m : Model) (s : Spec) (declared : List String) (sql : String) (kept : List Fed.Refresh) : Form :=
  let fn := str s.base.fn
  let dry := listF [fn, .sel 2, str "dry", col 3 1, resultsF m s true, receiptF s [] empty]
  let invalid := s.base.yields.filterMap fun (ft, paths) =>
    if (projection m s.base.fn ft paths).isNone then some ft else none
  let issue := s.missing ++ invalid
  if !issue.isEmpty then listF [fn, .sel 2, str "refused", str (", ".intercalate issue)]
  else
    let prepared := listF [.sel 1, .sel 2, .comp (.sel 1) (query sql [.sel 2]), .sel 3]
    .comp (.cond (eqF (col 3 2) (str "#"))
      (.cond (eqF (.sel 4) (str "live")) (liveF m s declared kept) dry)
      (listF [fn, .sel 2, str "refused", col 3 2])) prepared

/-- Snapshot every planned predicate's outstanding work before the first
receipt. A write to another entity can supply a missing call argument.
Dispatch in specification order and retain the role reader's order for
each predicate. Only a predicate with jobs needs its connection mode.
A receipt can state a fact that calls again (Motion.callsF), so the work is
looked for anew after calls were made, less what this write tried already:
at most once for each planned predicate, and the rest stays owed.
What an answer replaces is given for each call (Fed.refreshes). -/
def effectsF (m : Model) (specs : List Spec) (declared : List String) (request : Spec → String)
    (kept : Spec → List Fed.Refresh := fun _ => []) : Form :=
  if specs.isEmpty then empty else
  let probes := (specs.map (·.base.fn)).eraseDups.map fun fn => Obj.q [.q [.a owed, .n 1], .a fn]
  let tried := .comp (.alpha (listF [str owed, .sel 1, .sel 2])) (.sel 2)
  let pending := .comp diffF (.pair (.comp (.prim "app:roles") (.pair (.sel 1) (.const (.q probes)))) tried)
  let one (s : Spec) : Form :=
    let mode := Fed.heldF declared "DomainConnectsToFederationHasSendMode" s.base.conn
    let enabled := .comp (.prim "member") (.pair (.sel 3) (.const (.q [.a "dry", .a "live"])))
    let rows := .comp (.filter (eqF (.sel 2) (str s.base.fn))) (.sel 2)
    let jobs := .comp (.alpha (listF [col 1 1, col 2 3, col 1 3]))
      (.comp (.prim "distl") (.pair (.prim "id") (.sel 2)))
    let run := .comp (.cond enabled (.comp (.alpha (callF m s declared (request s) (kept s))) jobs) empty)
      (listF [.sel 1, .sel 2, mode])
    .comp (.cond (.comp (.prim "null") (.sel 2)) empty run) (.pair (.sel 1) rows)
  -- ⟨db, entries, whether to look⟩ to the same after one round of calls
  let round := .comp (listF [.sel 1, cat [.sel 2, .sel 3], .comp (.prim "not") (.comp (.prim "null") (.sel 3))])
    (listF [.sel 1, .sel 2, .comp (cat (specs.map one)) (.pair (.sel 1) pending)])
  .comp (.sel 2) (.comp (.iter specs.length (.cond (.sel 3) round (.prim "id"))) (listF [.sel 1, empty, .const T]))

/-- Attach effects only after the write returns committed. Exact inserts have no drops.
Unchanged answers retain their wire shape. -/
def afterF (write effects : Form) : Form :=
  let drops := .cond (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 2))))
    (col 2 3) empty
  let run := .comp effects (listF [.sel 1, col 2 2, drops])
  let report := .comp (.cond (.comp (.prim "null") (.sel 2)) (.sel 1)
    (cat [.sel 1, listF [listF [str "effects", .sel 2]]])) (.pair (.sel 2) run)
  .comp (.cond (eqF (col 2 1) (str "committed")) report (.sel 2)) (.pair (.sel 1) write)

end Core.Calls
