#!/bin/sh
# Runs every dialogue on every host and compares the answers, byte for byte: hosts/check.sh [host ...]
cd "$(dirname "$0")/.." || exit 1
out=$(mktemp -d)
node() { command node --stack-size=4000 hosts/js/arest.js "$@"; }
java() { command java --enable-preview --enable-native-access=ALL-UNNAMED -XX:-DontCompileHugeMethods -XX:+UseSerialGC -cp hosts/java/out Arest "$@"; }
python() { command python hosts/python/arest.py "$@"; }
csharp() { hosts/csharp/out/Arest "$@"; }
rust() { hosts/rust/out/release/arest "$@"; }
lean() { core/.lake/build/bin/arest "$@"; }
[ $# -gt 0 ] || set -- lean rust node java csharp python
bad=0
for h in "$@"; do
  "$h" test examples/*.dialogue > "$out/$h" 2> "$out/err" || { bad=1; echo "$h fails"; cat "$out/err"; cat "$out/$h"; }
  if cmp -s "$out/$1" "$out/$h"; then echo "$h: $(grep -o '[0-9]* of [0-9]* answers' "$out/$h" | awk '{a+=$1; b+=$3} END {print a " of " b}') answers as due"
  else bad=1; echo "$h does not answer as $1 does"; fi
done
exit $bad
