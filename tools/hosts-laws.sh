#!/bin/sh
# The laws through every host: the kernel's own (kernel.tests, through each host's program, as
# tools/java-runner/kernel-laws.sh runs them on Java) and, given a list, lambda's (arest.tests, each law over
# the booted base, through each host's law run). Each host answers alone; agreement is every host answering
# T for every law, and the table says which did not.
#
#   sh tools/hosts-laws.sh [lambda-law-list] [host...]
#   CASES=1 sh tools/hosts-laws.sh "" [host...]     the case table on each host, held to engine/shared/expected-cases.tsv
#   OPENAPI=1 sh tools/hosts-laws.sh "" [host...]   the OpenAPI document each host's program answers at `openapi`, held to
#                                                    one byte string and to OpenAPI 3.1 (OAS_PYTHON names a Python with
#                                                    openapi-spec-validator); asked twice, held in memory and over a copy
#                                                    of the base's database (AREST_STORE_DB), the two required alike
#
# Hosts: java js cs rust wasm lean (all by default), jstrict (Java with AREST_NO_TWINS and AREST_NO_MEMO: lambda as the
# other hosts run it, with no memo and no twin to hide a cost), and solidity: the contracts lambda generates, built and tested
# by forge (contracts/). The base is tools/base (AREST_CARRIERS to change it): build it
# with Java's compile-store of the metamodel, as its README says. Each host is built first where it builds.
# Output goes to tools/.laws/<host>.<suite>.out; the summary prints laws answered, T and seconds.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/.." && pwd)"
out="$here/.laws"; mkdir -p "$out"
list="${1:-}"; [ $# -gt 0 ] && shift
hosts="${*:-java js cs rust wasm lean}"
base="${AREST_CARRIERS:-$root/tools/base}"
# the JVM on Windows reads a classpath in Windows form, not the /c/... of this shell
lib="$(cd "$root/tools/lib" && { pwd -W 2>/dev/null || pwd; })"
# the Lean host's build tool: lake on the path, else elan's
lake="$(command -v lake 2>/dev/null || echo "$HOME/.elan/bin/lake")"
J="$lib/sqlite-jdbc.jar;$lib/slf4j-api.jar"

build() {
  case "$1" in
    java|jstrict) (cd "$root/tools/java-runner" && javac -nowarn -cp "../lib/junit-platform-console-standalone.jar;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar;." *.java) ;;
    cs) (cd "$root/tools/cs-runner" && dotnet build -c Release -v q -o bin/hosts >/dev/null && dotnet build laws -c Release -v q -o laws/bin/hosts >/dev/null) ;;
    rust) (cd "$root/tools/rust-host" && cargo build --release -q) ;;
    wasm) (cd "$root/tools/rust-host" && cargo rustc --release -q --lib --target wasm32-unknown-unknown --crate-type cdylib --no-default-features) ;;
    lean) (cd "$root/tools/lean-host" && $lake build -q) ;;
  esac
}

program() {   # the host's six-line contract, from its own directory: program <host> [address...]
  local h="$1"; shift
  case "$h" in
    java) (cd "$root/tools/java-runner" && java -Xss512m -Xmx6g -Dfile.encoding=UTF-8 -Dstdout.encoding=UTF-8 -cp "$J;." Program "$@") ;;
    jstrict) (cd "$root/tools/java-runner" && AREST_NO_TWINS=1 AREST_NO_MEMO=1 java -Xss512m -Xmx6g -Dfile.encoding=UTF-8 -Dstdout.encoding=UTF-8 -cp "$J;." Program "$@") ;;
    js) (cd "$root/tools/js-runner" && bun program.js "$@") ;;
    cs) (cd "$root/tools/cs-runner" && dotnet bin/hosts/cs-runner.dll "$@") ;;
    rust) (cd "$root/tools/rust-host" && ./target/release/arest-host "$@") ;;
    wasm) (cd "$root/tools/rust-host" && bun wasm.js "$@") ;;
  esac
}

lawrun() {    # the host's law run over the booted base
  case "$1" in
    java) (cd "$root/tools/java-runner" && java -Xss512m -Xmx6g -cp "$J;." Laws "$2") ;;
    jstrict) (cd "$root/tools/java-runner" && AREST_NO_TWINS=1 AREST_NO_MEMO=1 java -Xss512m -Xmx6g -cp "$J;." Laws "$2") ;;
    js) (cd "$root/tools/js-runner" && bun laws.js "$2") ;;
    cs) (cd "$root/tools/cs-runner" && dotnet laws/bin/hosts/cs-laws.dll "$2") ;;
    rust) (cd "$root/tools/rust-host" && ./target/release/arest-laws "$2") ;;
    wasm) (cd "$root/tools/rust-host" && bun wasm.js --laws "$2") ;;
  esac
}

printf "%-6s %-7s %6s %6s %8s\n" host suite laws T seconds
for h in $hosts; do
  if [ "$h" = solidity ]; then
    s=$(date +%s)
    (cd "$root/contracts" && forge test) > "$out/solidity.forge.out" 2>&1
    printf "%-6s %-7s %6s %6s %8s
" sol forge "$(grep -c '^\[\(PASS\|FAIL\)' "$out/solidity.forge.out")" "$(grep -c '^\[PASS' "$out/solidity.forge.out")" "$(( $(date +%s) - s ))"
    continue
  fi
  build "$h" || { echo "$h: build failed"; continue; }
  if [ "$h" = lean ]; then
    # Lean compiles the kernel's files with the host and runs each law as its law run does; lambda-parse reads every
    # lambda file as written, with Lean's own parser, evaluating nothing
    s=$(date +%s)
    (cd "$root/tools/lean-host" && AREST_CARRIERS="$base" $lake exe kernel-tests) > "$out/lean.kernel.out" 2>&1
    printf "%-6s %-7s %6s %6s %8s\n" lean kernel "$(grep -cE '^test:' "$out/lean.kernel.out")" "$(grep -cE '^test:[^ ]+ T ' "$out/lean.kernel.out")" "$(( $(date +%s) - s ))"
    kcounts="${kcounts:-} lean:$(grep -cE '^test:' "$out/lean.kernel.out")"
    s=$(date +%s)
    (cd "$root/tools/lean-host" && $lake exe lambda-parse) > "$out/lean.parse.out" 2>&1
    printf "%-6s %-7s %6s %6s %8s\n" lean parse "$(grep -cE '^\.\./\.\./' "$out/lean.parse.out")" "$(grep -cE '^\.\./\.\./.*definitions' "$out/lean.parse.out")" "$(( $(date +%s) - s ))"
    # the proofs: lake build LambdaHost checks every proof module (no executable imports them), and proof-axioms asks
    # Lean what every constant of them rests on. The theorems written in the source count, and count as expected only
    # when the build completes, no constant rests on more than Lean's three standard axioms (a sorry or an admit is
    # sorryAx there, whatever it is called in the source, and an axiom a module declares is named), and no `sorry`
    # stands in the sources, which covers an `example`, checked and then dropped from the environment. Where
    # proof-axioms says nothing, the row says FAILED rather than a count that reads as a pass
    s=$(date +%s)
    (cd "$root/tools/lean-host" && $lake build LambdaHost) > "$out/lean.proofs.out" 2>&1; built=$?
    (cd "$root/tools/lean-host" && $lake exe proof-axioms) > "$out/lean.axioms.out" 2>&1
    n=$(sed -n 's/^theorems \([0-9]*\) holes .*/\1/p' "$out/lean.axioms.out")
    holes=$(sed -n 's/^theorems [0-9]* holes \([0-9]*\)$/\1/p' "$out/lean.axioms.out")
    sorries=$(find "$root/tools/lean-host/LambdaHost" -name '*.lean' -exec cat {} + | grep -cE '\bsorry\b')
    if [ -z "$n" ] || [ -z "$holes" ]; then
      printf "%-6s %-7s %6s %6s %8s\n" lean proofs FAILED 0 "$(( $(date +%s) - s ))"
    else
      printf "%-6s %-7s %6s %6s %8s\n" lean proofs "$n" "$( [ "$built" = 0 ] && [ "$holes" = 0 ] && [ "$sorries" = 0 ] && echo "$n" || echo 0)" "$(( $(date +%s) - s ))"
    fi
    continue
  fi
  s=$(date +%s)
  ( export AREST_LAMBDA="$root/kernel" AREST_TESTS="$root/kernel.tests" AREST_SCENARIOS="$root/kernel.forms" AREST_CARRIERS="$base"; program "$h" ) > "$out/$h.kernel.out" 2>&1
  printf "%-6s %-7s %6s %6s %8s\n" "$h" kernel "$(grep -c ' [TF]$' "$out/$h.kernel.out")" "$(grep -c ' T$' "$out/$h.kernel.out")" "$(( $(date +%s) - s ))"
  kcounts="${kcounts:-} $h:$(grep -c ' [TF]$' "$out/$h.kernel.out")"
  if [ -n "$list" ]; then
    s=$(date +%s)
    ( export AREST_LAMBDA="$root/arest" AREST_TESTS="$root/arest.tests" AREST_SCENARIOS="$root/engine/shared/scenarios.canon" AREST_CARRIERS="$base"; lawrun "$h" "$list" ) > "$out/$h.lambda.out" 2>&1
    printf "%-6s %-7s %6s %6s %8s\n" "$h" lambda "$(grep -cE '^test:' "$out/$h.lambda.out")" "$(grep -cE '^test:[^ ]+ T ' "$out/$h.lambda.out")" "$(( $(date +%s) - s ))"
  fi
  # CASES=1: the case table, each host's answers over a store booted once (AREST_CASES), held to the golden; the
  # columns are the cases and those answered as the golden says, the rows that differ in <host>.cases.diff
  if [ -n "${CASES:-}" ]; then
    s=$(date +%s)
    ( export AREST_LAMBDA="$root/arest" AREST_TESTS="$root/arest.tests" AREST_SCENARIOS="$root/engine/shared/scenarios.canon" AREST_CARRIERS="$base" AREST_CASES="$root/engine/shared/expected-cases.tsv" AREST_CASES_OUT="$out/$h.cases"; lawrun "$h" "" ) > "$out/$h.cases.out" 2>&1
    set -- $(python -I "$here/cases-check.py" "$root/engine/shared/expected-cases.tsv" "$out/$h.cases" 2>/dev/null || true)
    printf "%-6s %-7s %6s %6s %8s\n" "$h" cases "${1:-0}" "${2:-0}" "$(( $(date +%s) - s ))"
  fi
  # OPENAPI=1: the host's program asked the address `openapi` over the same base, its document kept for the check below:
  # once held in memory, where lambda derives what a model implies itself, and once over a copy of the base's database
  # named in AREST_STORE_DB, where those fact types are read from their views as a served store reads them. The two are
  # required to be one document, and the digest of the copy's facts before and after (tools/db-facts-digest.py, which leaves
  # out the planner statistics the boot measures) says the read wrote none.
  if [ -n "${OPENAPI:-}" ]; then
    s=$(date +%s)
    ( export AREST_LAMBDA="$root/arest" AREST_TESTS="$root/arest.tests" AREST_SCENARIOS="$root/engine/shared/scenarios.canon" AREST_CARRIERS="$base"; program "$h" openapi ) > "$out/$h.openapi.json" 2> "$out/$h.openapi.err"
    printf "%-6s %-7s %6s %6s %8s\n" "$h" openapi "$(wc -c < "$out/$h.openapi.json")" bytes "$(( $(date +%s) - s ))"
    docs="${docs:-} $out/$h.openapi.json"
    if [ -f "$base/store.db" ]; then
      cp "$base/store.db" "$out/$h.openapi.db"
      d0=$(python -I "$here/db-facts-digest.py" "$out/$h.openapi.db")
      s=$(date +%s)
      ( export AREST_LAMBDA="$root/arest" AREST_TESTS="$root/arest.tests" AREST_SCENARIOS="$root/engine/shared/scenarios.canon" AREST_CARRIERS="$base" AREST_STORE_DB="$out/$h.openapi.db"; program "$h" openapi ) > "$out/$h.openapi-db.json" 2> "$out/$h.openapi-db.err"
      d1=$(python -I "$here/db-facts-digest.py" "$out/$h.openapi.db")
      printf "%-6s %-7s %6s %6s %8s  %s\n" "$h" open-db "$(wc -c < "$out/$h.openapi-db.json")" bytes "$(( $(date +%s) - s ))" "$( [ "$d0" = "$d1" ] && echo "facts unchanged" || echo "FACTS WRITTEN $d0 -> $d1")"
      docs="${docs:-} $out/$h.openapi-db.json"
    fi
  fi
done

# every host runs the kernel's whole suite: a host that ran fewer tests than another (a stale build, a short read)
# passed only what it ran, so the counts are held to one another
if [ -n "${kcounts:-}" ]; then
  n=$(for c in $kcounts; do echo "${c#*:}"; done | sort -u | wc -l)
  if [ "$n" -gt 1 ]; then echo "kernel: HOSTS RAN DIFFERENT NUMBERS OF TESTS:$kcounts"; else echo "kernel: every host ran ${kcounts##*:} tests"; fi
fi

# the OpenAPI target: every host's document one byte string, valid OpenAPI 3.1, and what its consumers read
if [ -n "${OPENAPI:-}" ] && [ -n "${docs:-}" ]; then
  python -I "$here/openapi-check.py" $docs | sed 's/^/openapi: /'
fi
