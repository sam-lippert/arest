#!/bin/sh
# On every host: each function it has of its own gives what its definition in the file gives (`laws`), and the examples
# get the same answers, byte for byte. Then every definition is lifted to a closed λ-term. hosts/check.sh [host ...]
cd "$(dirname "$0")/.." || exit 1
out=$(mktemp -d)
node() { command node --stack-size=4000 hosts/js/arest.js "$@"; }
java() { command java --enable-preview --enable-native-access=ALL-UNNAMED -XX:+UseSerialGC -cp hosts/java/out Arest "$@"; }
python() { command python hosts/python/arest.py "$@"; }
# Python without the shortcut that writes the definitions as Python
plain() { AREST_PLAIN=1 command python hosts/python/arest.py "$@"; }
csharp() { hosts/csharp/out/Arest "$@"; }
rust() { hosts/rust/out/release/arest "$@"; }
lean() { core/.lake/build/bin/arest "$@"; }
[ $# -gt 0 ] || set -- lean rust node java csharp python plain
bad=0
for h in "$@"; do
  { "$h" laws && "$h" test examples/*.dialogue; } > "$out/$h" 2> "$out/err" || { bad=1; echo "$h fails"; cat "$out/err"; cat "$out/$h"; }
  if cmp -s "$out/$1" "$out/$h"; then
    echo "$h: $(head -1 "$out/$h"), $(grep -o '[0-9]* of [0-9]* answers' "$out/$h" | awk '{a+=$1; b+=$3} END {print a " of " b}') answers as due"
  else bad=1; echo "$h does not answer as $1 does"; fi
done
command node hosts/js/lift.js || bad=1
exit $bad
