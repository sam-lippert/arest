import Lake
open Lake DSL System

package arest where

/-- The platform layer, which Lean's own C compiler builds, so that nothing but Lean is needed. -/
def platformO (pkg : Package) (name : String) : FetchM (Job FilePath) := do
  let src ← inputTextFile <| pkg.dir / "platform" / s!"{name}.c"
  buildLeanO (pkg.buildDir / "platform" / s!"{name}.o") src #[]
    #["-O2", "-fPIC", "-Wno-incompatible-pointer-types"]

target host.o pkg : FilePath := platformO pkg "host"

/-- The readings that the program holds; a change in them builds it again. -/
input_dir library where
  path := "library"
  text := true

lean_lib Arest where
  needs := #[`@/library]

/-- Writes the lambda file: `lake exe emit ../lambda/arest`. -/
lean_exe emit where
  root := `Emit
  supportInterpreter := true
  moreLinkObjs := #[host.o]
  moreLinkArgs := if Platform.isWindows then #["-Wl,--stack,268435456"] else #["-ldl"]

@[default_target]
lean_exe arest where
  root := `Main
  moreLinkObjs := #[host.o]
  moreLinkArgs := if Platform.isWindows then #["-lws2_32", "-lgdi32", "-luser32", "-Wl,--stack,268435456"] else #["-ldl"]

lean_lib Ast where
  needs := #[`@/library]

lean_exe ast where
  root := `AstMain
  moreLinkArgs := if Platform.isWindows then #["-Wl,--stack,268435456"] else #[]

lean_exe astemit where
  root := `AstEmit
  supportInterpreter := true
  moreLinkObjs := #[host.o]
  moreLinkArgs := if Platform.isWindows then #["-Wl,--stack,268435456"] else #["-ldl"]
