"""One app served by the core, a peer of tools/java-runner/Host.java.

JSON-RPC on stdio, one message to a line, and every answer is a DEF the census wrote for the app (tools/lean-host,
Core.Serve): app:tools for the tools listed, verb:<name> for a call, over <database, caller, arguments>. The store directory
holds those DEFs (app.lam) and the database (store.db), both written by tools/java-runner/Compile.java. The core reads
lambda/base, the driver of the store and the app's DEFs, and no other lambda.

    python host.py <store directory>                        serve MCP on stdio
    python host.py <store directory> --call <tool> <json>   one call, answered on stdout

AREST_BASE names lambda/base, by default where it stands in this repository, and AREST_DRIVER the driver of the store, by
default the file sqlite beside it. The caller is this process's login, AREST_LOGIN; a login by credential
(AREST_LOGIN_URL) is the Java host's, and this one does not start with one. A call (--call) the verb does not answer
exits 1.
"""

import json
from pathlib import Path
import sys
import time

import web
import wire
from arest import Bottom, Ev, load_defs, setting
from registrations import Registrations
from storage import Store


def program(folder):
    """The DEFs of the app in a store directory. A cell of a store holds a whole store, in cells/<name> of its directory, and
    has the program of the one it is in until one of its own is compiled into it."""
    at = folder
    while not (at / "app.lam").exists() and at.parent.name == "cells":
        at = at.parent.parent
    return at / "app.lam" if (at / "app.lam").exists() else folder / "app.lam"


class Host:
    def __init__(self, folder):
        if setting("AREST_LOGIN_URL"):
            raise Bottom("host: a login by credential is the Java host's")
        folder = Path(folder).resolve()
        if not (folder / "store.db").exists():
            raise Bottom(f"host: {folder.as_posix()} has no store.db; the Java host's Compile writes one")
        base = Path(setting("AREST_BASE", Path(__file__).resolve().parents[2] / "lambda/base")).resolve().as_posix()
        load_defs(base)
        load_defs(Path(setting("AREST_DRIVER", Path(base).parent / "sqlite")).resolve().as_posix())
        load_defs(program(folder).as_posix())
        self.database, self.login = (folder / "store.db").as_posix(), setting("AREST_LOGIN")
        self.store = Store(self.database)
        Registrations(base, self.store)

    def invoke(self, name, args):
        """A verb over its arguments. What reads the store to say what it writes holds the store's writer from before it
        reads (lambda/base's host:holds)."""
        verb = "verb:" + name
        with self.store.call(reserved=Ev("host:holds", verb) == "T"):
            return Ev(verb, (self.database, self.login, args))

    def call(self, name, given):
        """The JSON text of what a verb answers, or what went wrong, and whether it went wrong."""
        args = wire.member(given, "args", given)
        args = args if type(args) is tuple else (args,)
        try:
            return wire.write(self.invoke(name, args)), False
        except Exception as e:
            return self.say("route:unanswered", name, str(e)), True

    def say(self, name, *operands):
        return wire.write(Ev(name, operands))

    def tools(self):
        return [{"name": str(name), "description": str(said), "inputSchema": {"type": "object", "properties": {"args": {"type": "array"}}}}
                for name, said, *_ in Ev("app:tools", self.database)]

    def handle(self, line):
        """The reply to a message, or None where it asks for none."""
        message, asked = wire.parse(line), json.loads(line).get("id")
        method, params = str(wire.member(message, "method")), wire.member(message, "params", ())
        if method == "initialize":
            result = {"protocolVersion": "2024-11-05", "capabilities": {"tools": {}}, "serverInfo": {"name": "arest", "version": "1.0.0"}}
        elif method == "tools/list":
            result = {"tools": self.tools()}
        elif method == "tools/call":
            text, wrong = self.call(str(wire.member(params, "name")), wire.member(params, "arguments", ()))
            result = {"content": [{"type": "text", "text": text}], "isError": wrong}
        elif asked is None:
            return None
        else:
            return failed(asked, self.say("route:unknown_method", method))
        return wire.write({"jsonrpc": "2.0", "id": asked, "result": result})


def failed(asked, why):
    return wire.write({"jsonrpc": "2.0", "id": asked, "error": {"code": -32603, "message": why}})


def main(folder, *args):
    # an answer is UTF-8 on every platform, half a character written as JSON escapes it
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace", newline="\n", line_buffering=True)
    sys.stdin.reconfigure(encoding="utf-8", newline="\n")
    began = time.monotonic()
    host = Host(folder)

    def told(what):
        print(f"host: {what} in {(time.monotonic() - began) * 1000:.0f} ms", file=sys.stderr)
    told(f"{Path(folder).as_posix()} loaded")
    if args[:1] == ("--http",) and len(args) == 2:
        web.listen(host, int(args[1]))
    if args:
        if args[0] != "--call" or len(args) < 2:
            raise Bottom("host: usage: host.py <store directory> [--call <tool> <json> | --http <port>]")
        began = time.monotonic()
        text, wrong = host.call(args[1], wire.parse(args[2]) if len(args) > 2 else ())
        told(args[1] + " answered")
        print(text)
        return int(wrong)
    for line in sys.stdin:
        if line.strip():
            try:
                reply = host.handle(line)
            except Exception as e:
                reply = failed(None, str(e))
            if reply is not None:
                print(reply)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(*sys.argv[1:]))
    except Bottom as e:
        sys.exit(str(e))
