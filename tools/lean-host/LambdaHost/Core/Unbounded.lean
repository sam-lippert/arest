import LambdaHost.Core.Publication
import LambdaHost.Core.SqliteDriver

/-! # What keeps an app from the limit of its writes

A write takes no more steps than the app, what the write reaches and what one lookup answers set (Core.Change.served_steps),
where the app keeps a few conditions. They are decided here, each that fails with what fails it (Core.Change.Taken.of). -/
namespace Core.Change
open Join (JRule Leg Arg)

/-- What keeps an app from the limit (served_steps), each told. -/
def unbounded (A : Serve.App) (ps : List Sql.Place) : List String :=
  let D := sourceOf A
  let read := Std.HashSet.ofList (D.S.lits.map (·.1))
  let asks := asked A
  let heads := D.S.rules.map (·.head) ++ D.folds.map (·.1.head)
  (if stratB A.whole.lv then [] else ["its rules are not stratified"]) ++
  ((A.whole.rules.filter fun r => Join.saidFirst r.legs != r.legs).map fun r => "a rule of " ++ r.head ++ " denies before it says") ++
  ((A.whole.aggs.filter fun a => Join.saidFirst a.jr.legs != a.jr.legs).map fun a => "an aggregate of " ++ a.head ++ " denies before it says") ++
  ((A.whole.aggs.filter fun a => !Join.safeB { a.jr with legs := saidOf a.jr }).map fun a => "an aggregate of " ++ a.head ++ " folds what it does not bind") ++
  ((A.whole.aggs.filter fun a => !decide (a.nkey < a.jr.out.length)).map fun a => "an aggregate of " ++ a.head ++ " has no value") ++
  (if A.ik = "" || !heads.contains A.kept then [] else ["a rule concludes " ++ A.kept]) ++
  (if A.passed = "" || !heads.contains A.passed then [] else ["a rule concludes " ++ A.passed]) ++
  (if A.passed = "" || A.cur != A.ik then [] else ["what an instance is and where it stands share a name"]) ++
  (if A.ik = "" then [] else ((typesOf A ++ heads).filter fun k => (A.ik ++ " ").toList.isPrefixOf k.toList).map fun k => k ++ " has the name of a filing") ++
  ((asks.filter fun p => read.contains p.1).map fun p => p.1 ++ " is asked of the store, and the readings give it") ++
  (([A.ik, A.kept, A.cur, A.passed].filter read.contains).map fun k => k ++ " is kept, and the readings give it") ++
  ((Publication.unasked asks (Sql.placesOf ps)).map fun p => p.1 ++ " has no place to be asked at") ++
  ((ps.filter fun x => !x.fits).map fun x => x.ft ++ " has a place that the store's driver does not take")

end Core.Change
