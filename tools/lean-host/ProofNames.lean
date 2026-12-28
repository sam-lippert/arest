import Lean

/-!
Lossless literal fields of a theorem's FORML facts. A dotted name keeps its
string components, numeric components (#3), and anonymous root (~) distinct.
A reserved character inside a component is a decimal character escape %n;.
All decoders demand the canonical spelling. The enclosing sentence supplies
its own literal delimiters.
-/
namespace ProofNames
open Lean

private def reserved (c : Char) : Bool :=
  c.toNat ≤ 32 || (127 ≤ c.toNat && c.toNat ≤ 159) || c.toNat == 8232 || c.toNat == 8233 ||
    ".,#~()%=:'<".toList.contains c

private def escape (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := if reserved c then out ++ "%" ++ toString c.toNat ++ ";" else out.push c
  return out

private def unescape (s : String) : Except String String := do
  let first :: rest := s.splitOn "%" | return ""
  let mut out := first
  for part in rest do
    let digits := (part.takeWhile Char.isDigit).toString
    let tail := part.drop digits.length
    let some n := digits.toNat? | throw "expected a decimal character escape"
    let c := Char.ofNat n
    if c.toNat != n || !tail.startsWith ";" then throw "invalid character escape"
    out := out.push c ++ (tail.drop 1).toString
  return out

private def pieces : Name → List String → List String
  | .anonymous, acc => acc
  | .str p s, acc => pieces p ((if s.isEmpty then "~empty" else escape s) :: acc)
  | .num p n, acc => pieces p (("#" ++ toString n) :: acc)

def name (n : Name) : String :=
  if n == .anonymous then "~" else String.intercalate "." (pieces n [])

def readName (s : String) : Except String Name := do
  if s == "~" then return .anonymous
  let mut n := Name.anonymous
  for part in s.splitOn "." do
    if part.startsWith "#" then
      let some i := (part.drop 1).toString.toNat? | throw "invalid numeric name component"
      n := .num n i
    else
      let value ← if part == "~empty" then pure "" else unescape part
      n := .str n value
  if name n != s then throw "invalid name spelling"
  return n

def names (ns : List Name) : String := String.intercalate ", " (ns.map name)

def readNames (s : String) : Except String (List Name) :=
  if s.isEmpty then pure [] else (s.splitOn ", ").mapM readName

/- Construct levels with the raw constructors. Simplifying a maximum or
normalizing a successor can change the exact term the kernel stored. -/
private def level : Level → String
  | .zero => "0"
  | .param n => let s := name n; if s == "0" then "param(0)" else s
  | .mvar id => "meta(" ++ name id.name ++ ")"
  | .succ u => "succ(" ++ level u ++ ")"
  | .max u v => "max(" ++ level u ++ ", " ++ level v ++ ")"
  | .imax u v => "imax(" ++ level u ++ ", " ++ level v ++ ")"

def levels (us : List Level) : String := String.intercalate ", " (us.map level)

private def readLevel : Nat → List String → Except String (Level × List String)
  | 0, _ => throw "level exceeds its token count"
  | _, [] => throw "missing universe level"
  | fuel + 1, tag :: "(" :: tokens => do
    match tag with
    | "param" | "meta" =>
      let n :: ")" :: rest := tokens | throw "expected a name in parentheses"
      let id ← readName n
      return (if tag == "param" then .param id else .mvar ⟨id⟩, rest)
    | "succ" =>
      let (u, ")" :: rest) ← readLevel fuel tokens | throw "missing successor argument"
      return (.succ u, rest)
    | "max" | "imax" =>
      let (u, "," :: more) ← readLevel fuel tokens | throw "missing first maximum argument"
      let (v, ")" :: rest) ← readLevel fuel more | throw "missing second maximum argument"
      return (if tag == "max" then .max u v else .imax u v, rest)
    | _ => throw "unknown universe constructor"
  | _ + 1, "0" :: rest => pure (.zero, rest)
  | _ + 1, n :: rest => do return (.param (← readName n), rest)

def readLevels (s : String) : Except String (List Level) := do
  if s.isEmpty then return []
  let spaced := ((s.replace "(" " ( ").replace ")" " ) ").replace "," " , "
  let tokens := (spaced.splitOn " ").filter (!·.isEmpty)
  let mut rest := tokens
  let mut out := []
  let fuel := tokens.length
  for _ in tokens do
    let (u, tail) ← readLevel fuel rest
    out := u :: out
    if tail.isEmpty then break
    let "," :: more := tail | throw "missing level separator"
    rest := more
  let us := out.reverse
  if levels us != s then throw "invalid universe spelling"
  return us

/- Preserve syntax as constructor data. Pretty-printing a quotation loses
positions, hygiene, unresolved alternatives and missing tokens. Raw slices
retain the whole backing string and both UTF-8 byte offsets. -/
private def rawJson (s : Substring.Raw) : Json :=
  .arr #[.str s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def readRaw : Json → Except String Substring.Raw
  | .arr #[.str s, a, b] => do return ⟨s, ⟨← a.getNat?⟩, ⟨← b.getNat?⟩⟩
  | _ => throw "malformed raw substring in syntax metadata"

private def infoJson : SourceInfo → Json
  | .none => .str "none"
  | .synthetic a b c => .arr #[.str "synthetic", toJson a.byteIdx, toJson b.byteIdx, .bool c]
  | .original l a r b => .arr #[.str "original", rawJson l, toJson a.byteIdx, rawJson r, toJson b.byteIdx]

private def readInfo : Json → Except String SourceInfo
  | .str "none" => pure .none
  | .arr #[.str "synthetic", a, b, .bool c] => do
    return .synthetic ⟨← a.getNat?⟩ ⟨← b.getNat?⟩ c
  | .arr #[.str "original", l, a, r, b] => do
    return .original (← readRaw l) ⟨← a.getNat?⟩ (← readRaw r) ⟨← b.getNat?⟩
  | _ => throw "malformed source information in syntax metadata"

private def refJson : Syntax.Preresolved → Json
  | .namespace n => .arr #[.str "namespace", .str (name n)]
  | .decl n fields => .arr #[.str "decl", .str (name n), toJson fields]

private def readRef : Json → Except String Syntax.Preresolved
  | .arr #[.str "namespace", .str n] => do return .namespace (← readName n)
  | .arr #[.str "decl", .str n, fields] => do return .decl (← readName n) (← fromJson? fields)
  | _ => throw "malformed identifier resolution in syntax metadata"

private partial def syntaxJson : Syntax → Json
  | .missing => .str "missing"
  | .atom i s => .arr #[.str "atom", infoJson i, .str s]
  | .ident i raw n refs =>
    .arr #[.str "ident", infoJson i, rawJson raw, .str (name n), .arr (refs.toArray.map refJson)]
  | .node i k args => .arr #[.str "node", infoJson i, .str (name k), .arr (args.map syntaxJson)]

private partial def readSyntax : Json → Except String Syntax
  | .str "missing" => pure .missing
  | .arr #[.str "atom", i, .str s] => do return .atom (← readInfo i) s
  | .arr #[.str "ident", i, raw, .str n, .arr refs] => do
    return .ident (← readInfo i) (← readRaw raw) (← readName n) (← refs.toList.mapM readRef)
  | .arr #[.str "node", i, .str k, .arr args] => do
    return .node (← readInfo i) (← readName k) (← args.mapM readSyntax)
  | _ => throw "malformed syntax metadata"

private def value : DataValue → Except String String
  | .ofBool b => pure (toString b)
  | .ofName n => pure ("name:" ++ name n)
  | .ofNat n => pure ("natural:" ++ toString n)
  | .ofInt i => pure ("integer:" ++ toString i)
  | .ofString s => pure ("text:" ++ escape s)
  | .ofSyntax stx => pure ("syntax:" ++ escape (syntaxJson stx).compress)

private def readValue (s : String) : Except String DataValue := do
  if s == "true" then return .ofBool true
  if s == "false" then return .ofBool false
  match s.splitOn ":" with
  | ["name", n] => return .ofName (← readName n)
  | ["natural", n] =>
    let some i := n.toNat? | throw "invalid natural in metadata"
    return .ofNat i
  | ["integer", n] =>
    let some i := n.toInt? | throw "invalid integer in metadata"
    return .ofInt i
  | ["text", v] => return .ofString (← unescape v)
  | ["syntax", v] => return .ofSyntax (← readSyntax (← Json.parse (← unescape v)))
  | _ => throw "unknown metadata value"

/-- Rebuild the entry list directly, preserving key order and repeated keys. -/
def metadata (m : MData) : Except String String := do
  let entries ← m.entries.mapM fun (k,v) => do return name k ++ " = " ++ (← value v)
  return String.intercalate ", " entries

def readMetadata (s : String) : Except String MData := do
  if s.isEmpty then return {}
  let entries ← (s.splitOn ", ").mapM fun item => do
    let [k,v] := item.splitOn " = " | throw "malformed metadata entry"
    return (← readName k, ← readValue v)
  let m : MData := ⟨entries⟩
  if (← metadata m) != s then throw "invalid metadata spelling"
  return m

section
private def unusual : Name :=
  .str (.num (.str .anonymous "") 7) "part.'(a, b)~#%\nλ"

private def parameters : List Level :=
  [.zero, .param (.str .anonymous "0"), .succ (.max (.param `u) (.param `u)),
   .imax (.mvar ⟨unusual⟩) (.param `max)]

private def annotations : MData :=
  ⟨[(`flag, .ofBool true), (`a, .ofNat 3), (`a, .ofInt (-12)), (unusual, .ofName unusual),
    (`text, .ofString "a = b, x:y\n'"), (`blank, .ofString "")]⟩

#guard name `List.map == "List.map"
#guard name (.num `a 3) != name (.str `a "3")
#guard (readName (name unusual)).toOption == some unusual
#guard (readNames (names [.anonymous, unusual])).toOption == some [.anonymous, unusual]
#guard (readName "A..B").toOption.isNone
#guard (readName "A.%46").toOption.isNone
#guard (readLevels (levels parameters)).toOption == some parameters
#guard (readLevels "max(u, v").toOption.isNone
#guard (readLevels "u, ").toOption.isNone
#guard ((metadata annotations >>= readMetadata).toOption.map (·.entries)) == some annotations.entries

private def tree : Syntax :=
  .node (.synthetic ⟨2⟩ ⟨7⟩ true) unusual
    #[.missing, .atom .none "a 'quote', x:y = λ%\n\\", .node (.synthetic ⟨8⟩ ⟨9⟩ false) .anonymous #[],
      .ident (.original ⟨" α  ", ⟨0⟩, ⟨1⟩⟩ ⟨1⟩ ⟨" α  ", ⟨3⟩, ⟨5⟩⟩ ⟨3⟩)
        ⟨" α  ", ⟨1⟩, ⟨3⟩⟩ unusual [.namespace unusual, .decl (.num `A 9) ["α", "b.c", ""]]]

private def syntaxRoundTrip (stx : Syntax) : Bool :=
  match metadata ⟨[(`node, .ofSyntax stx), (`node, .ofSyntax .missing)]⟩ >>= readMetadata with
  | .ok ⟨[(`node, .ofSyntax s), (`node, .ofSyntax .missing)]⟩ =>
    s.eqWithInfo stx && syntaxJson s == syntaxJson stx
  | _ => false

#guard syntaxRoundTrip .missing
#guard syntaxRoundTrip tree
#guard (readMetadata "node = syntax:missing").toOption.isNone
#guard (readMetadata "node = syntax:\"missing\"%32;").toOption.isNone
#guard (readSyntax (.arr #[.str "atom", .str "unknown", .str "x"])).toOption.isNone
#guard (readSyntax (.arr #[.str "node", .str "none", .str "bad..name", .arr #[]])).toOption.isNone
#guard (readRef (.arr #[.str "decl", .str "N", .arr #[.bool false]])).toOption.isNone
#guard (readRaw (.arr #[.str "abc", toJson (-1 : Int), toJson 3])).toOption.isNone
end

/-- The modules a caller names, each after a `--module` that opens the arguments, and what follows them. A library
of another project is read so, where its compiled modules are on `LEAN_PATH`. -/
def modulesNamed : List String → List Name × List String
  | "--module" :: m :: rest =>
    let (modules, args) := modulesNamed rest
    (m.toName :: modules, args)
  | args => ([], args)

/-- A declaration of a module the environment was opened for, or of a module below one of them. -/
def declaredInRead (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let declaredIn := env.header.moduleNames[i.toNat]!
  return env.header.imports.any (·.module.isPrefixOf declaredIn)

end ProofNames
