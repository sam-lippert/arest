import Census
open Census Verbalization

/- Run from tools/lean-host using lake env lean on this file after building readings-census.
An existential over a join is projected before it is denied. Each negative
example has a positive witness under a different owner. A single-pane
MonoView needs content but can omit navigation. -/

private def readScope (root : System.FilePath) (source : String) : IO (List Verbalization.Obj) := do
  let tokenize := fun s =>
    let (m,raw) := body (semiBase s)
    (m,modalFirst (toks {ruled := saysIf raw} raw))
  let lines := (sentences source).map tokenize
  let mut all := lines
  for path in (← readingsIn "../../metamodel") ++ [(root / "ui.md").toString] do
    all := ((sentences (← IO.FS.readFile path)).map tokenize) ++ all
  let vocab := ((all.flatMap fun (m,ts) => nouns ts ++ definedNouns m ts).filter (!·.isEmpty)).eraseDups
  let S := Verbalization.vocabulary vocab
  let mut out := #[]
  for (_,ts) in lines do
    let some o := parseSentence S ts | throw (IO.userError s!"refused {repr ts}")
    if parse S (verbalize o) != some o then throw (IO.userError "round trip")
    out := out.push o
  return out.toList

def scopeCheck : IO Unit := do
  let root : System.FilePath := (← IO.getEnv "AREST_UI_READINGS").getD "../../../apps/ui/readings"
  let ds ← readScope root ((← IO.FS.readFile (root / "design.md")) ++ "\n" ++
    (← IO.FS.readFile (root / "monoview.md")))
  let sch := Core.schemaOf ds
  let pop : List Core.Fact := [
    ("PanePreferenceIsForAppRole", ["p","a"]), ("PanePreferenceHasOverrideSource", ["p","app-default"]),
    ("PanePreferenceIsForAppRole", ["q","b"]), ("PanePreferenceHasOverrideSource", ["q","user"]),
    ("ThemeHasThemeMode", ["a","dark"]), ("ThemeHasThemeMode", ["b","light"]),
    ("ColorRoleIsRequiredOfEveryTheme",["ink"]), ("ColorTokenBelongsToTheme", ["black","a"]),
    ("ColorTokenHasColorRole", ["black","ink"]),
    ("MonoViewHasDefaultInteractionMode", ["a","pointer"]), ("MonoViewHasDefaultInteractionMode", ["b","pointer"]),
    ("MonoViewHasDefaultInteractionMode", ["c","pointer"]), ("MonoViewHasDefaultPaneMode", ["c","single-pane"]),
    ("RegionBelongsToMonoView",["left","a"]), ("RegionHasRegionSlot",["left","content"]),
    ("RegionHasRegionRole",["left","navigation"]), ("RegionBelongsToMonoView",["right","b"]),
    ("RegionHasRegionSlot",["right","detail"]), ("RegionHasRegionRole",["right","detail"])]
  let expected : List Core.Fact := [
    ("MonoViewIncludesAContentRegion", ["a"]), ("MonoViewIncludesNavigation", ["a"]),
    ("ThemeProvidesColorRole", ["a","ink"]), ("AppRoleHasAnApplicationDefault", ["a"]),
    ("MonoViewLacksAContentRegion", ["b"]), ("MonoViewLacksAContentRegion", ["c"]),
    ("MonoViewLacksNavigation", ["b"]), ("ThemeLacksColorRole", ["b","ink"]),
    ("AppRoleLacksADefaultPanePreference", ["b"])]
  let completed : List Core.Fact := pop ++ [
    ("PanePreferenceIsForAppRole", ["r","b"]), ("PanePreferenceHasOverrideSource", ["r","app-default"]),
    ("ColorTokenBelongsToTheme", ["grey","b"]), ("ColorTokenHasColorRole", ["grey","ink"]),
    ("RegionBelongsToMonoView", ["bar","b"]), ("RegionHasRegionRole", ["bar","navigation"]),
    ("RegionBelongsToMonoView", ["body","b"]), ("RegionHasRegionSlot", ["body","content"])]
  let repaired : List Core.Fact := [
    ("MonoViewIncludesAContentRegion", ["a"]), ("MonoViewIncludesNavigation", ["a"]),
    ("ThemeProvidesColorRole", ["a","ink"]), ("AppRoleHasAnApplicationDefault", ["a"]),
    ("MonoViewIncludesAContentRegion", ["b"]), ("MonoViewIncludesNavigation", ["b"]),
    ("ThemeProvidesColorRole", ["b","ink"]), ("AppRoleHasAnApplicationDefault", ["b"]),
    ("MonoViewLacksAContentRegion", ["c"])]
  for (input, expected) in [(pop, expected), (pop.reverse, expected),
      (completed, repaired), (completed.reverse, repaired)] do
    let derived := (Core.modelSpec sch input).filter fun f => !input.contains f
    unless derived.length == expected.length && expected.all derived.contains do
      throw (IO.userError s!"unexpected closure {repr derived}")
  IO.println "Verified the missing and restored witnesses in both population orders."

#eval scopeCheck
