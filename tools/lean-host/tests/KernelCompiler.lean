import LambdaHost.Core.KernelLoader

open Core Core.KernelCompiler Algebra

private def fuel := 100000

-- Four library definitions, in addition to the evaluator's own primitives
-- and combining forms. No application or metamodel definition is loaded.
private def reduced : Mu.Defs := KernelBasis.table

private def expect (label : String) (program arg expected : V) : IO Unit := do
  for (name, defs) in [("small", reduced), ("full", dedupTable)] do
    let some result := den defs (fun _ => none) fuel program arg
      | throw (IO.userError s!"{label} failed to return a value with {name} library")
    unless Mu.veq result expected do
      throw (IO.userError s!"{label} ({name}) returned {(Mu.showV result).take 200}, expected {(Mu.showV expected).take 200}")

-- Compare the emitted code as well as the complete ordered list of offending pairs.
-- A missing answer must fail even when a constraint expects no violations.
private def trial (label ft : String) (ks : List Nat) (rows : List (List String))
    (count : Nat) : IO Unit := do
  let p : List Fact := ("other", []) :: rows.map (ft, ·)
  let some (.q pairs) := rho dSeed (ucObj ft ks) (popObj p)
    | throw (IO.userError s!"{label} has no seed answer")
  unless pairs.length == count do
    throw (IO.userError s!"{label} expected {count} ordered violations, got {pairs.length}")
  expect (label ++ " compiler") compiler.toV (payload ft ks).toV (compileUC ft ks).toV
  expect (label ++ " checker") (call ft ks) (popObj p).toV (Obj.q pairs).toV

def main : IO Unit := do
  trial "unary" "R" [1] [["a","1"],["a","2"]] 0
  trial "unary conflict" "R" [1] [["a","1"],["b","1"],["a","1"]] 4
  let rows := [["a","1","x"],["a","1","y"],["b","1","x"]]
  trial "composite" "R" [0,2] rows 0
  for ks in [[0,2], [2,0]] do
    trial s!"composite conflict {ks}" "R" ks (rows ++ [["a","2","x"]]) 2
  trial "empty key" "R" [] [["a"],["b"]] 2
  trial "no matching rows" "R" [0] [] 0
  let wide := (List.range 16).map toString
  trial "wide" "R" (List.range 16).reverse [wide ++ ["x"],wide ++ ["y"]] 2
  trial "names as data" "apply" [0] [["COMP","apply"],["COMP","UC"],["CONST","id"]] 2
  -- One fact type has two roles. The role identifies its fact type, even
  -- when an alternate reading presents the roles in the opposite order.
  for (k, valid) in [(1, true), (0, false)] do
    let s := seedProjection [⟨hasRole, ["Fact Type", "Role"], [[k]], [[1,0]]⟩]
    let p := (describe s).reverse
    let expected := if valid then some s else none
    unless reflect p == s && check fuel s == valid && boot fuel p == expected && bootstrap p == expected do
      throw (IO.userError s!"wrong uniqueness verdict for role {k}")
  unless (boot 0 seed).isNone && (KernelLoader.load 0 seed).isNone do
    throw (IO.userError "zero fuel admitted the seed")
  for p in [seed, seed.reverse] do
    unless KernelLoader.load fuel p == some metaSchema &&
        boot fuel p == some metaSchema && bootstrap p == some metaSchema do
      throw (IO.userError "compiled boot and seed specification must both recover the metaschema")
    let s := reflect p
    for u in s.ucs do
      expect u.name (call u.ft (positions s u)) (popObj p).toV (.q #[])
  let extra := [("Unrelated", []), (hasRole, ["foreign", "opaque"]), (playedBy, ["Type", "opaque"])]
  let repeated := (atPos, [hasRole ++ ".1","1",hasRole ++ ".primary"])
  let mixed := extra ++ seed
  let missing := mixed.erase repeated
  let other := (spans, [hasRole ++ ".uc.1","opaque"])
  for raw in [mixed, mixed.reverse, missing, repeated :: mixed, other :: mixed] do
    let projection := KernelSeed.slice raw
    expect "selection" KernelSelection.program.toV (popObj raw).toV (popObj projection).toV
    unless KernelLoader.load fuel raw == bootstrap projection do
      throw (IO.userError "reader disagrees with structural reference")
  unless KernelLoader.load fuel mixed == some metaSchema &&
      [missing, repeated :: mixed, other :: mixed].all
        (fun p => (KernelLoader.load fuel p).isNone) do
    throw (IO.userError "changed seed evidence admitted or unrelated facts rejected")
  -- Deleting a dependency must not silently turn a failed test into a pass.
  unless reduced.size == 4 do throw (IO.userError "seed library changed size")
  for name in reduced.keys do
    if (den (reduced.erase name) (fun _ => none) fuel (call hasRole [1]) (popObj seed).toV).isSome then
      throw (IO.userError s!"unexpectedly succeeded without {name}")
  IO.println "Verified the four-definition library, 9 generated checkers, both role assignments, zero fuel, and both seed orders."
