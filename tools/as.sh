#!/usr/bin/env bash
# as.sh <app> <verb> [<args json>] : one verb on an app's store, asked as whoever runs it.
#
# The caller is AREST_LOGIN. Where AREST_LOGIN_URL names an identity provider's endpoint that answers who holds a
# credential, AREST_LOGIN is that credential and the caller is the user it answers (Router.loginOf), so a person adds
# a fact as themselves, with what their user is authorized for, and nothing a call says can make it anyone else. A
# write that a transition performs on is performed from here, as the served app would.
#
#   AREST_LOGIN='<scheme> <key>' AREST_LOGIN_URL='https://<provider>/<who-am-i>' \
#     tools/as.sh <app> assert '[[["<Fact Type>", "<value>", "<value>"]]]'
#
# The store is ~/.arest/stores/<app> unless AREST_STORE_ROOT names another root. The Java host (tools/java-runner) must
# be compiled.
set -euo pipefail
R=$(cd "$(dirname "$0")/.." && pwd)
app=${1:?app}; verb=${2:?verb}; args=${3:-[]}
store=${AREST_STORE_ROOT:-$HOME/.arest/stores}/$app
case "${OSTYPE:-}" in
  msys*|cygwin*|win*) sep=';'; R=$(cygpath -m "$R"); store=$(cygpath -m "$store") ;;
  *) sep=':' ;;
esac
cp="$R/tools/java-runner${sep}$R/tools/lib/sqlite-jdbc.jar${sep}$R/tools/lib/slf4j-api.jar"
AREST_BASE="$R/lambda/base" \
  java -Xss512m -Xmx${AREST_APP_HEAP:-2g} -cp "$cp" Host "$store" --call "$verb" "{\"args\": $args}" 2> >(grep -v '^SLF4J' >&2)
