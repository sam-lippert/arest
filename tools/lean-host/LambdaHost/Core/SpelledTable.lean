import LambdaHost.Core.TextTable
import LambdaHost.Core.Json
import LambdaHost.Core.DesignSteps
import LambdaHost.Core.Http
import LambdaHost.Core.Rewrite
import LambdaHost.Core.FrameIndex
/-
WHAT THE PROOFS ABOUT LETTERS, JSON, THE STEPS OF DESIGN, THE ALGEBRA OF PROGRAMS AND AN APP'S PAGES ASSUME, LAMBDA/BASE HAS: the definitions that they rest on and that neither the core's
table nor the lookups' holds, each as lambda/base writes it, with those.
-/
namespace Core
open Mu Algebra Theta

def spelled1 : List (String × V) :=
  [("charislow", Letters.L.«charislow»), ("charup:pairs", Letters.L.«charup:pairs»), ("charup", Letters.L.«charup»),
   ("strip_prefix", Letters.L.«strip_prefix»), ("escape_html:esc", Letters.L.«escape_html:esc»),
   ("escape_html", Letters.L.«escape_html»), ("or:boolp", Letters.L.«or:boolp»), ("or", Letters.L.«or»),
   ("rotl", Letters.L.«rotl»), ("rotr", Letters.L.«rotr»), ("theta:nth", Letters.L.«theta:nth»),
   ("theta:last", Letters.L.«theta:last»), ("theta:butlast", Letters.L.«theta:butlast»)]

def spelled2 : List (String × V) :=
  [("slug:alnum", Letters.L.«slug:alnum»), ("slug:step", Letters.L.«slug:step»),
   ("slug:trimlead", Letters.L.«slug:trimlead»), ("slug", Letters.L.«slug»), ("json:read", Json.L.«json:read»),
   ("json:val", Json.L.«json:val»), ("json:pick", Json.L.«json:pick»), ("json:sp", Json.L.«json:sp»),
   ("json:delim", Json.L.«json:delim»), ("json:ws", Json.L.«json:ws»), ("json:str", Json.L.«json:str»),
   ("json:str_end", Json.L.«json:str_end»), ("json:str_step", Json.L.«json:str_step»)]

def spelled3 : List (String × V) :=
  [("json:numbered", Json.L.«json:numbered»), ("json:four", Json.L.«json:four»), ("json:ascii", Json.L.«json:ascii»),
   ("json:unesc", Json.L.«json:unesc»), ("json:word", Json.L.«json:word»), ("json:stray", Json.L.«json:stray»),
   ("json:word_end", Json.L.«json:word_end»), ("json:scalar", Numerals.L.«json:scalar»),
   ("json:obj", Json.L.«json:obj»), ("json:obj_end", Json.L.«json:obj_end»), ("json:member", Json.L.«json:member»),
   ("json:arr", Json.L.«json:arr»), ("json:arr_end", Json.L.«json:arr_end»)]

def spelled4 : List (String × V) :=
  [("json:more", Json.L.«json:more»), ("json:next", Json.L.«json:next»), ("json:rest", Json.L.«json:rest»),
   ("csdp:lookup", Steps.L.«csdp:lookup»), ("csdp:column", Steps.L.«csdp:column»),
   ("csdp:role_sets", Steps.L.«csdp:role_sets»), ("csdp:picked", Steps.L.«csdp:picked»),
   ("csdp:unique", Steps.L.«csdp:unique»), ("csdp:keep_unique", Steps.L.«csdp:keep_unique»),
   ("csdp:unique_sets", Steps.L.«csdp:unique_sets»), ("csdp:narrower", Steps.L.«csdp:narrower»),
   ("csdp:lone", Steps.L.«csdp:lone»), ("csdp:keep_smallest", Steps.L.«csdp:keep_smallest»)]

def spelled5 : List (String × V) :=
  [("csdp:smallest", Steps.L.«csdp:smallest»), ("csdp:s4_ft", Steps.L.«csdp:s4_ft»), ("csdp:s4", Steps.L.«csdp:s4»),
   ("csdp:mandatory_pos", Steps.L.«csdp:mandatory_pos»),
   ("csdp:keep_mandatory_pos", Steps.L.«csdp:keep_mandatory_pos»), ("csdp:s5_ft", Steps.L.«csdp:s5_ft»),
   ("csdp:s5", Steps.L.«csdp:s5»), ("csdp:subtype_pair_p", Steps.L.«csdp:subtype_pair_p»),
   ("csdp:keep_subtype_pair", Steps.L.«csdp:keep_subtype_pair»),
   ("csdp:subtype_candidates", Steps.L.«csdp:subtype_candidates»), ("csdp:populated_p", Steps.L.«csdp:populated_p»),
   ("csdp:s2", Steps.L.«csdp:s2»), ("csdp:uc_wide_p", Steps.L.«csdp:uc_wide_p»)]

def spelled6 : List (String × V) :=
  [("csdp:ft_elementary_p", Steps.L.«csdp:ft_elementary_p»), ("csdp:elementary_p", Steps.L.«csdp:elementary_p»),
   ("csdp:s7", Steps.L.«csdp:s7»), ("csdp:s1", Steps.L.«csdp:s1»), ("csdp:s3", Steps.L.«csdp:s3»),
   ("csdp:s6", Steps.L.«csdp:s6»), ("csdp", Steps.L.«csdp»)]

def spelled7 : List (String × V) :=
  [("rewrite:is_comp", L.«rewrite:is_comp»), ("rewrite:is_cons", L.«rewrite:is_cons»), ("rewrite:is_alpha2", L.«rewrite:is_alpha2»),
   ("rewrite:splice", L.«rewrite:splice»), ("rewrite:drop_id", L.«rewrite:drop_id»), ("rewrite:index", L.«rewrite:index»),
   ("rewrite:pick", L.«rewrite:pick»), ("rewrite:cancel", L.«rewrite:cancel»), ("rewrite:scan", L.«rewrite:scan»),
   ("rewrite:rebuild", L.«rewrite:rebuild»), ("rewrite:step", L.«rewrite:step»), ("rewrite:normalize", L.«rewrite:normalize»),
   ("theta:zip", L.«theta:zip»)]

/-- All of them, with what is asked of an app's pages and answered. -/
def spelledNamed : List (String × V) := thetaNamed ++ (spelled1 ++ (spelled2 ++ (spelled3 ++ (spelled4 ++ (spelled5 ++ (spelled6 ++ (spelled7 ++ Http.written)))))))

/-- The core's table and those. -/
def spelledTable : Defs := spelledNamed.foldr (fun p t => t.insert p.1 p.2) coreTable

/-- A name that the core's table leaves out and that the mu resolves by a definition alone. -/
abbrev Unheld (l : List (String × V)) : Prop := ∀ p ∈ l, coreTable[p.1]? = none ∧ Unresolved (fun _ => none) p.1

set_option maxRecDepth 8000 in
private theorem fresh1 : Unheld spelled1 := by
  simp only [Unheld, spelled1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh2 : Unheld spelled2 := by
  simp only [Unheld, spelled2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh3 : Unheld spelled3 := by
  simp only [Unheld, spelled3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh4 : Unheld spelled4 := by
  simp only [Unheld, spelled4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh5 : Unheld spelled5 := by
  simp only [Unheld, spelled5, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh6 : Unheld spelled6 := by
  simp only [Unheld, spelled6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem fresh7 : Unheld spelled7 := by
  simp only [Unheld, spelled7, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem freshAsked : Unheld Http.written := by
  simp only [Unheld, Http.written, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

theorem spelledNamed_fresh : Unheld spelledNamed := by
  intro p m
  simp only [spelledNamed, List.mem_append] at m
  rcases m with m | m | m | m | m | m | m | m | m
  · exact thetaNamed_fresh p m
  · exact fresh1 p m
  · exact fresh2 p m
  · exact fresh3 p m
  · exact fresh4 p m
  · exact fresh5 p m
  · exact fresh6 p m
  · exact fresh7 p m
  · exact freshAsked p m

theorem spelledTable_on : OnBase spelledTable := by
  intro k
  rw [spelledTable, get_named]
  cases h : spelledNamed.lookup k with
  | none => exact .inl (by simp)
  | some v => exact .inr (spelledNamed_fresh (k, v) (mem_of_named h))

theorem spelled_at {k : String} {v : V} (h : spelledNamed.lookup k = some v) : spelledTable[k]? = some v := by
  rw [spelledTable, get_named, h]; rfl

theorem spelledTable_named : NamedDefs spelledTable :=
  thetaNamed_defs spelledTable_on fun h => spelled_at (by rw [spelledNamed, List.lookup_append, h]; rfl)

set_option maxRecDepth 8000 in
/-- lambda/base's definitions are what the proofs about letters, sequences' places and an address's last part assume. -/
theorem spelledTable_letters : Letters.LetterDefs spelledTable :=
  { toCaseDefs := spelledTable_on.caseDefs,
    islow := spelled_at rfl, ups := spelled_at rfl, capital := spelled_at rfl,
    strip := spelled_at rfl, html1 := spelled_at rfl, html := spelled_at rfl,
    boolp := spelled_at rfl, or_ := spelled_at rfl, rotl := spelled_at rfl,
    rotr := spelled_at rfl, at_ := spelled_at rfl, final := spelled_at rfl,
    butlast := spelled_at rfl, alnum := spelled_at rfl, step := spelled_at rfl,
    trimlead := spelled_at rfl, slug := spelled_at rfl }

set_option maxRecDepth 8000 in
/-- And those about JSON. -/
theorem spelledTable_json : Json.JsonDefs spelledTable :=
  { toAddressDefs := spelledTable_on.addressDefs,
    read := spelled_at rfl, val := spelled_at rfl, pick := spelled_at rfl,
    sp := spelled_at rfl, delim := spelled_at rfl, ws := spelled_at rfl,
    str := spelled_at rfl, str_end := spelled_at rfl, str_step := spelled_at rfl,
    numberedJ := spelled_at rfl, four_ := spelled_at rfl, asciiJ := spelled_at rfl,
    unesc := spelled_at rfl, word := spelled_at rfl, stray := spelled_at rfl,
    word_end := spelled_at rfl, scalar := spelled_at rfl, obj := spelled_at rfl,
    obj_end := spelled_at rfl, member_ := spelled_at rfl, arr := spelled_at rfl,
    arr_end := spelled_at rfl, more := spelled_at rfl, next := spelled_at rfl,
    rest := spelled_at rfl, stream := spelledTable_named.stream }

set_option maxRecDepth 8000 in
/-- And those about the steps of design. -/
theorem spelledTable_steps : Steps.StepDefs spelledTable :=
  { toTextDefs := spelledTable_on.textDefs, theta := spelledTable_named.toThetaDefs,
    lookup := spelled_at rfl, column := spelled_at rfl, role_sets := spelled_at rfl,
    pickedS := spelled_at rfl, unique := spelled_at rfl, keep_unique := spelled_at rfl,
    unique_sets := spelled_at rfl, narrower := spelled_at rfl, lone := spelled_at rfl,
    keep_smallest := spelled_at rfl, smallest := spelled_at rfl, s4_ft := spelled_at rfl,
    s4 := spelled_at rfl, mandatory_pos := spelled_at rfl, keep_mandatory_pos := spelled_at rfl,
    s5_ft := spelled_at rfl, s5 := spelled_at rfl, subtype_pair := spelled_at rfl,
    keep_subtype_pair := spelled_at rfl, candidates := spelled_at rfl, populated := spelled_at rfl,
    s2 := spelled_at rfl, wide := spelled_at rfl, ft_elementary := spelled_at rfl,
    elementary := spelled_at rfl, s7 := spelled_at rfl, s1 := spelled_at rfl,
    s3 := spelled_at rfl, s6 := spelled_at rfl, procedure := spelled_at rfl }

/-- And those about the algebra of programs. -/
theorem spelledTable_rewriting : Rewriting.RewriteDefs spelledTable :=
  { toDedupDefs := spelledTable_on.dedupDefs,
    is_comp := spelled_at rfl, is_cons := spelled_at rfl, is_alpha2 := spelled_at rfl,
    splice := spelled_at rfl, drop_id := spelled_at rfl, index := spelled_at rfl,
    pick := spelled_at rfl, cancel := spelled_at rfl, scan := spelled_at rfl,
    rebuild := spelled_at rfl, step := spelled_at rfl, normalize := spelled_at rfl }

set_option maxRecDepth 8000 in
/-- And those about what is asked of an app's pages and answered. -/
theorem spelledTable_asked : Http.HttpDefs spelledTable :=
  { toThetaDefs := spelledTable_named.toThetaDefs,
    held := by
      simp only [Http.written, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact spelled_at rfl }

theorem spelledTable_zip : spelledTable["theta:zip"]? = some L.«theta:zip» := spelled_at rfl

end Core
