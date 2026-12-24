import Census
open Census Verbalization

/- Run from tools/lean-host using lake env lean on this file after building readings-census. It reads the ui library.
An abstract control is paired with the native control that implements the same interface, on every platform that has
one (iFactr, IPairable). A platform that has none for it is named, and one control's pair excuses no other's. -/

private def readScope (source : String) : IO (List Verbalization.Obj) := do
  let tokenize := fun s =>
    let (m,raw) := body (semiBase s)
    (s,m,modalFirst (toks {ruled := saysIf raw} raw))
  let lines := (sentences source).map tokenize
  let mut all := lines
  for path in ← readingsIn "../../metamodel" do
    all := ((sentences (← IO.FS.readFile path)).map tokenize) ++ all
  let vocab := ((all.flatMap fun (_,m,ts) => nouns ts ++ definedNouns m ts).filter (!·.isEmpty)).eraseDups
  let S := Verbalization.vocabulary vocab
  let mut out := #[]
  for (_,_,ts) in lines do
    match parseSentence S ts with
    | some o =>
      if parse S (verbalize o) != some o then throw (IO.userError "round trip")
      out := out.push o
    | none =>
      unless (Verbalization.definedSubtypeOf S ts).isSome do throw (IO.userError s!"refused {repr ts}")
  let defined := definitionsOf S lines out.toList
  unless defined.refused.isEmpty do throw (IO.userError "refused a subtype's definition")
  return out.toList ++ defined.objs.toList

def scopeCheck : IO Unit := do
  let root : System.FilePath := (← IO.getEnv "AREST_UI_READINGS").getD "../../../apps/ui/readings"
  -- App is declared by the organizations library
  let ds ← readScope ("App is an entity type.\n\n" ++ (← IO.FS.readFile (root / "ui.md")))
  let sch := Core.schemaOfFast ds
  let implements := "AbstractControlImplementsInterface"
  let native := fun name interface platform => [("NativeControlImplementsInterface", [name, interface]),
    ("NativeControlIsOnPlatform", [name, platform])]
  let pop : List Core.Fact := [(implements, ["email", "textbox"]), (implements, ["send", "button"])] ++
    native "TextField" "textbox" "desk" ++ native "PushButton" "button" "desk" ++ native "input" "textbox" "page"
  let asked := ["AbstractControlIsPairedWithNativeControl", "AbstractControlLacksAPairOnPlatform"]
  let paired : List Core.Fact := [("AbstractControlIsPairedWithNativeControl", ["email", "TextField"]),
    ("AbstractControlIsPairedWithNativeControl", ["email", "input"]),
    ("AbstractControlIsPairedWithNativeControl", ["send", "PushButton"])]
  let expected := paired ++ [("AbstractControlLacksAPairOnPlatform", ["send", "page"])]
  let completed := pop ++ native "submit" "button" "page"
  let repaired := paired ++ [("AbstractControlIsPairedWithNativeControl", ["send", "submit"])]
  for (input, expected) in [(pop, expected), (pop.reverse, expected),
      (completed, repaired), (completed.reverse, repaired)] do
    let derived := (Core.modelSpec sch input).filter fun f => asked.contains f.1
    unless derived.length == expected.length && expected.all derived.contains do
      throw (IO.userError s!"unexpected closure {repr derived}")
  let note : List Core.Fact := [(implements, ["note", "textarea"]), ("AbstractControlHasSubmitKey", ["note", "NoteText"]),
    ("TextAreaHasPlaceholder", ["note", "What was said"]), ("TextAreaHasTextCompletion", ["note", "auto-capitalize"]),
    ("TextAreaHasTextCompletion", ["note", "offer-suggestions"]), ("TextBoxHasKeyboardType", ["note", "email"])]
  for facts in [note, note.reverse] do
    let d := Core.FieldDesign.design facts "Note Text" false "NoteText"
    unless d.widget.name == "textarea" && d.placeholder == "What was said" && d.keyboard == "alphanumeric" &&
        d.completion == "auto-capitalize offer-suggestions" do
      throw (IO.userError s!"unexpected field {d.widget.name} {d.placeholder} {d.keyboard} {d.completion}")
  unless (Core.FieldDesign.design note "Note Text" false "OtherText").widget.name == "textbox" do
    throw (IO.userError "a control drew a field it is not submitted under")
  IO.println "Verified a field's control and its members."
  IO.println "Verified the pairs, and the control a platform lacks one for, in both population orders."

#eval scopeCheck
