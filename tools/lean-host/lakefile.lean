/-
The Lean host. Lean's own parser reads lambda's files as written (LambdaHost.Syntax: DEF, DOC and PART are Lean
commands, the vocabulary Lean syntax), the one strict mu is a total Lean function of its fuel (LambdaHost.Mu), and the
platform names are the other hosts' (LambdaHost.Platform), SQLite among them through Lean's C FFI (c/shim.c).

  lake build                                      the kernel's files read and compiled with the host, and every
                                                  proof (LambdaHost.Admissibility, .Verbalization, .Finiteness,
                                                  .Algebra, .Steps, .AlgebraLambda) checked
  AREST_CARRIERS=<base dir> lake exe kernel-tests  the kernel's unit tests, one by one, as every host's test run prints them
  AREST_CARRIERS=<base dir> lake exe den-agree     the same tests through the runner and through den (Algebra's meaning),
                                                  their answers compared
  lake exe lambda-parse                           whether Lean's parser takes lambda's files as written, nothing evaluated
  lake exe proof-axioms                           each proof's axioms: a theorem resting on more than the standard three
                                                  (a sorry, an admit, an axiom of a module's own) is a hole, and fails
  AREST_CARRIERS=<base dir> lake exe lambda-tests <test...>  lambda's unit tests over the booted base, lambda read at run time;
                                                  a list file's line may give a test its own budget of steps

Every evaluation of the host is bounded: the mu counts its steps, and past AREST_STEPS (default 10^11; `off` counts
none) it answers "out of steps", each test's line saying the steps it took.

SQLite is the amalgamation the Rust host builds (its libsqlite3-sys crate, which `cargo fetch` in tools/rust-host
puts in Cargo's registry), so the two hosts link one SQLite; AREST_SQLITE_DIR names a directory holding sqlite3.c and
sqlite3.h instead. Lean's own sysroot is freestanding (the headers its generated C needs, no C library), so the C is
compiled by the platform's C compiler for the same target: GCC, MinGW-w64 on Windows.
-/
import Lake
open Lake DSL System

package «lean-host» where

-- a default target, so that a plain `lake build` checks the proofs: a proof no executable imports is built only here
@[default_target]
lean_lib LambdaHost where

-- the kernel's files, which Kernel.lean reads with PART while it compiles: inputs of the library, so that a change to
-- any of them rebuilds it (Lake tracks a module's imports, not what an elaborator reads)
input_file kernelDefsFile where
  path := "../../kernel"
  text := true

input_file kernelTestsFile where
  path := "../../kernel.tests"
  text := true

input_file kernelFormsFile where
  path := "../../kernel.forms"
  text := true

lean_lib Kernel where
  needs := #[kernelDefsFile, kernelTestsFile, kernelFormsFile]

lean_lib KernelTable where
  needs := #[kernelDefsFile, kernelFormsFile]

-- the lambda files LambdaHost.AlgebraLambda, LambdaHost.Core.Bridge, LambdaHost.Core.Dedup, LambdaHost.Core.Tables
-- and LambdaHost.Core.FrameIndex read DEFs from (DEFS_OF) while they compile, so that a change to any of them rebuilds
-- the proofs about them; declared after LambdaHost, so that this library, not LambdaHost, owns those modules
input_file lambdaBaseFile where
  path := "../../lambda/base"
  text := true

input_file lambdaReadFile where
  path := "../../lambda/read"
  text := true

input_file lambdaFactsFile where
  path := "../../lambda/facts"
  text := true

lean_lib AlgebraLambda where
  roots := #[`LambdaHost.AlgebraLambda, `LambdaHost.Core.Bridge, `LambdaHost.Core.Dedup, `LambdaHost.Core.Tables,
    `LambdaHost.Core.FrameIndex]
  needs := #[lambdaBaseFile, lambdaReadFile, lambdaFactsFile]

input_file kernelMeasureFile where
  path := "../../kernel.measure"
  text := true

lean_lib GridSizing where
  roots := #[`LambdaHost.Core.GridSizing]
  needs := #[kernelMeasureFile]

/-- The directory holding sqlite3.c and sqlite3.h: AREST_SQLITE_DIR, else the Rust host's libsqlite3-sys in Cargo's
registry. -/
def sqliteDir : IO FilePath := do
  if let some d := ← IO.getEnv "AREST_SQLITE_DIR" then return d
  let cargo ← match ← IO.getEnv "CARGO_HOME" with
    | some c => pure (FilePath.mk c)
    | none => pure (FilePath.mk ((← IO.getEnv "USERPROFILE").getD ((← IO.getEnv "HOME").getD ".")) / ".cargo")
  let src := cargo / "registry" / "src"
  if ← src.isDir then
    for idx in ← src.readDir do
      if ← idx.path.isDir then
        for crate in ← idx.path.readDir do
          if crate.fileName.startsWith "libsqlite3-sys-" then
            let d := crate.path / "sqlite3"
            if ← (d / "sqlite3.c").pathExists then return d
  throw (IO.userError "no SQLite amalgamation: run `cargo fetch` in tools/rust-host, or set AREST_SQLITE_DIR")

def cc : FilePath := "gcc"

target sqlite3.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "sqlite3.o"
  let srcJob ← inputTextFile <| (← sqliteDir) / "sqlite3.c"
  buildO oFile srcJob #["-O2", "-DSQLITE_THREADSAFE=0", "-DSQLITE_OMIT_LOAD_EXTENSION"] #[] cc

target shim.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "shim.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "shim.c"
  buildO oFile srcJob #["-O2", "-I", (← sqliteDir).toString, "-I", (← getLeanIncludeDir).toString] #[] cc

extern_lib leanhostc pkg := do
  let s ← fetch <| pkg.target ``sqlite3.o
  let h ← fetch <| pkg.target ``shim.o
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanhostc") #[s, h]

-- lambda's unit tests over the booted base, lambda read while the host runs
lean_exe «lambda-tests» where
  root := `Tests
  supportInterpreter := true
  moreLinkArgs := #["-Wl,--stack,1073741824"]

-- what each proof rests on, asked of Lean: a theorem whose proof uses an axiom beyond the three standard ones is a hole
lean_exe «proof-axioms» where
  root := `Axioms
  supportInterpreter := true

lean_lib ProofNames where
lean_lib StatementReading where

lean_exe «proof-readings» where
  root := `ProofFacts
  moreLinkArgs := #["-Wl,--stack,1073741824"]

lean_exe «proof-sources» where
  root := `ProofSources
  moreLinkArgs := #["-Wl,--stack,1073741824"]

lean_exe «kernel-boot» where
  root := `tests.KernelBoot
  moreLinkArgs := #["-Wl,--stack,1073741824"]

lean_exe «kernel-derivations» where
  root := `tests.KernelDerivations
  moreLinkArgs := #["-Wl,--stack,1073741824"]

lean_exe «kernel-query» where
  root := `KernelQuery
  moreLinkArgs := #["-Wl,--stack,1073741824"]

-- whether Lean's parser takes lambda's files as written, nothing evaluated
lean_exe «lambda-parse» where
  root := `Parse
  supportInterpreter := true

-- the kernel's unit tests through the runner and through den, LambdaHost.Algebra's meaning (the same mu over Except,
-- no registrations), their answers held to each other
lean_exe «den-agree» where
  root := `DenAgree
  supportInterpreter := true
  moreLinkArgs := #["-Wl,--stack,1073741824"]

@[default_target]
lean_exe «kernel-tests» where
  root := `Main
  -- carrier:cells reads a text with Lean's own parser while the host runs, which interprets the imported grammar
  supportInterpreter := true
  -- lambda recurses past a default thread's stack, as on every host
  moreLinkArgs := #["-Wl,--stack,1073741824"]

-- how much of a corpus of readings the proved parser reads, and how much of that the core compiles
lean_exe «readings-census» where
  root := `Census
  moreLinkArgs := #["-Wl,--stack,1073741824"]
