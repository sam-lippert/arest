"""Check that every host serves a store the core built alike.

Run python -B tools/lean-host/tests/hosts.py after building readings-census, the Java host and
  dotnet build tools/cs-runner/host -c Release -o tools/cs-runner/host/bin/host
  cargo build --release --bin arest-serve --manifest-path tools/rust-host/Cargo.toml
  cargo rustc --release --lib --target wasm32-unknown-unknown --crate-type cdylib --no-default-features (in rust-host)
Java's answers are the ones the others are held to, reply by reply, and so is the database it leaves. The JavaScript
host is also held to the HTTP and stream tests of streams.py, and the C# host's HTTP and the Rust host's, which the UEFI
server shares, to Java's answers. The fixture has no connectors or registered effects.
"""

import contextlib
import json
import os
import shutil
import sqlite3
import subprocess
import threading
import unittest
from http.client import HTTPConnection

import explain
import streams
from effects import CENSUS, HOSTS, durable

CARD = 'änne "x" \\ 😀\n#1'
# Reads, writes that commit, writes refused for what they are and for what they break, and calls no verb answers.
CALLS = [
    ("explain", [["RoomIsWet", "shed"]]),
    ("assert", [["PersonTurnedValve", "bob", "v1"]]),
    ("assert", [["PersonTurnedValve", "ann", "v1"], ["ValveJammedAtSetting", "v2", "high"]]),
    ("get", "hall"),
    ("ask", [["1", "RoomIsWet"]]),
    ("explain", [["RoomIsWet", "attic"]], [["PersonTurnedValve", "bob", "v3"]]),
    ("retract", [["Person", "ann"], ["PersonTurnedValve", "v1"]]),
    ("get", "hall"),
    ("assert", [["PersonWasInRoom", CARD, "attic"], ["PersonTurnedValve", CARD, "v3"]]),
    ("get", CARD),
    ("assert", [["ValveJammedAtSetting", "v3", "no such setting"]]),
    ("assert", [["NoSuchFactType", "x", 1.50, 1e3, True, None]]),
    ("resource", ["SupportCase", "SC-1042"]),
    ("actions", "SC-1042"),
    ("submit", "SupportCase", "SC-1042", "Assign case", []),
    ("submit", "SupportCase", "SC-1042", "Assign case", []),
    ("submit", "SupportCase"),
    ("resource", ["SupportCase", "SC-1042"]),
    ("describe", "RoomIsWet"),
    ("propose", "PersonWasInRoom"),
    ("say", "ValveIsInRoom", ["v1", "hall"]),
    ("orient", "leaks"),
    ("nav",),
    ("query", ["sum", "FactTypeHasArity", 2, 2]),
    ("nosuch",),
]


def said(reply):
    """A reply, less what a host itself says of a call no verb answers, which follows the core's own words."""
    result = reply.get("result", {})
    if result.get("isError"):
        [content] = result["content"]
        return [*json.loads(content["text"])[:3], result["isError"], reply["id"]]
    return reply


class Hosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = CENSUS.parent.parent.resolve() / ("hosts-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.root)
        cls.env = streams.compile_desk(cls.root, explain.MODEL)
        cls.java = cls.run_host("java")

    @classmethod
    def run_host(cls, name):
        """The replies to the calls, one host over its own copy of the store, and the database after them. The hosts that
        are held to Java's serve it as a cell of the app's store, which has the program of the app."""
        store = app = cls.root / name
        shutil.copytree(cls.root / "registry", app)
        if name not in ("java", "durable"):
            store = app / "cells/north"
            store.mkdir(parents=True)
            shutil.move(app / "store.db", store)
        lines = [{"jsonrpc": "2.0", "id": "first", "method": "initialize", "params": {}},
                 {"jsonrpc": "2.0", "method": "notifications/initialized"},
                 {"jsonrpc": "2.0", "id": 0, "method": "tools/list"},
                 {"jsonrpc": "2.0", "id": 0.5, "method": "nosuch"}]
        lines += [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": verb, "arguments": {"args": args}}}
                  for i, (verb, *args) in enumerate(CALLS, 1)]
        text = "".join(json.dumps(line, ensure_ascii=False) + "\n" for line in lines)
        env = {**cls.env, **durable(name, store)}
        done = subprocess.run([*HOSTS[name], store], cwd=cls.root, env=env, input=text, capture_output=True,
                              encoding="utf-8", timeout=400)
        if done.returncode:
            raise RuntimeError(done.stderr[-1800:])
        with contextlib.closing(sqlite3.connect(store / "store.db")) as db:
            return [json.loads(line) for line in done.stdout.splitlines()], list(db.iterdump())

    def alike(self, name):
        replies, held = self.run_host(name)
        self.assertEqual(len(replies), len(self.java[0]))
        for mine, theirs, call in zip(replies, self.java[0], ["initialize", "tools/list", "nosuch", *CALLS]):
            with self.subTest(call=call):
                self.assertEqual(said(mine), said(theirs))
        self.assertEqual(held, self.java[1])

    def test_java(self):
        replies = {CALLS[r["id"] - 1][0]: r["result"] for r in self.java[0] if isinstance(r["id"], int) and r["id"] > 0}
        self.assertTrue(replies["nosuch"]["isError"])
        self.assertFalse(replies["resource"]["isError"], replies["resource"])
        # a sum folds the value addition of lambda/base: each total is a multiple of the arity it is for
        totals = json.loads(replies["query"]["content"][0]["text"])
        self.assertTrue(totals)
        self.assertTrue(all(int(total) % int(arity) == 0 for arity, total in totals), totals)
        said = [json.loads(r["result"]["content"][0]["text"])[0] for r in self.java[0]
                if isinstance(r["id"], int) and r["id"] > 0 and CALLS[r["id"] - 1][0] in ("assert", "retract")]
        self.assertEqual(said, ["refused", "committed", "committed", "committed", "refused", "refused"])

    def test_js(self):
        self.alike("js")

    def test_cs(self):
        self.alike("cs")

    def test_rust(self):
        self.alike("rust")

    def test_wasm(self):
        self.alike("wasm")

    def test_py(self):
        self.alike("py")

    def test_durable(self):
        self.alike("durable")


class JavaScriptStreams(streams.Streams):
    """The HTTP surface and its streams, on the JavaScript host. The router and WatchCheck are Java's."""
    test_router = test_sign_in = test_watch_plan = test_local_transport = None

    def command(self, _, *args):
        return [*HOSTS["js"], *args]


class JavaScriptMcp(streams.Streams):
    """MCP over HTTP for a client elsewhere: one address and one token, for one caller, and the tools that judge a call by
    its caller. tests/worker.py has the protocol and the grants."""
    test_standalone = test_connection_limit = test_watch_plan = test_edits = test_router = test_sign_in = None
    TOKEN = "a token that only this test knows, and long enough"

    def command(self, _, *args):
        return [*HOSTS["js"], *args]

    def ask(self, method="tools/list", params=None, path="/mcp", verb="POST", **headers):
        headers = {"Content-Type": "application/json", "Authorization": "Bearer " + self.TOKEN, **headers}
        message = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params or {}}
        with contextlib.closing(HTTPConnection("127.0.0.1", self.port, timeout=45)) as conn:
            conn.request(verb, path, json.dumps(message) if verb == "POST" else None, headers)
            r = conn.getresponse()
            said = r.read().decode()
            return r.status, json.loads(said) if r.status == 200 else said

    def test_listener(self):
        # it does not open without a token of some length and the name of the caller
        for given in [{}, {"AREST_MCP_TOKEN": "short"}, {"AREST_MCP_TOKEN": self.TOKEN, "AREST_LOGIN": ""}]:
            with self.subTest(given=given):
                run = subprocess.run(self.command("Host", "registry", "--mcp", "0"), cwd=self.root, env={**self.env, **given},
                                     stdin=subprocess.DEVNULL, capture_output=True, encoding="utf-8", timeout=170)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("AREST_MCP_TOKEN", run.stderr)
        self.env = {**self.env, "AREST_MCP_TOKEN": self.TOKEN}
        self.start("Host", "registry", "--mcp", "0")
        self.assertEqual(self.ask(Authorization="")[0], 401)
        self.assertEqual(self.ask(Authorization="Bearer " + self.TOKEN[:-1])[0], 401)
        self.assertEqual(self.ask(Origin="https://elsewhere.example")[0], 403)
        self.assertEqual(self.ask(verb="GET")[0], 405)
        # the token opens nothing else
        for path in ["/", "/SupportCase", "/submit"]:
            self.assertEqual([self.ask(path=path, verb=verb)[0] for verb in ("GET", "POST")], [404, 404])
        names = {t["name"] for t in self.ask()[1]["result"]["tools"]}
        self.assertEqual(names, {"resource", "navigate", "panes", "actions", "submit"})
        self.assertEqual(self.ask("tools/call", {"name": "facts", "arguments": {}})[1]["error"]["code"], -32602)
        said = self.ask("tools/call", {"name": "resource", "arguments": {"args": [["SupportCase", "SC-1042"]]}})[1]["result"]
        self.assertFalse(said["isError"], said)
        self.assertEqual(dict(json.loads(said["content"][0]["text"]))["status"], "200")


JSON = {"Content-Type": "application/json"}
FRAME = [[], [], [["master", 400]], [], [], []]
MEMO = "/MemoCard/A%2FB"
# method, path, headers, and the body: a value, or the text itself, or what a resource now offers
REQUESTS = [
    ("GET", "/", {}, None),
    ("GET", "/SupportCase", {}, None),
    ("GET", "/SupportCase/SC-1042", {}, None),
    ("GET", "/SupportCase/SC-1042?x=1", {}, None),
    ("GET", "/SupportCase/SC-1042", {"Accept": "application/json, text/html;q=0"}, None),
    ("GET", "/SupportCase/SC-1042", {"Accept": "text/html"}, None),
    ("GET", "/SupportCase/SC-1042", {"Accept": "image/png, Text/HTML ; q=0.5"}, None),
    ("GET", "/SupportCase/SC-1042", {"Accept": "text/html; q=0.000"}, None),
    ("GET", "/SupportCase/none", {}, None),
    ("GET", "/SupportCase/none", {"Accept": "text/html"}, None),
    ("GET", "/SupportCase//x", {}, None),
    ("GET", "/SupportCase/%0A", {}, None),
    ("GET", "/NoSuchType", {}, None),
    ("GET", "/", {"Origin": "https://elsewhere.example"}, None),
    ("GET", "/", {"Sec-Fetch-Site": "cross-site"}, None),
    ("GET", "/", {"Referer": "https://elsewhere.example/a"}, None),
    ("GET", "/", {"Host": "elsewhere.example"}, None),
    ("PUT", "/SupportCase", JSON, []),
    ("POST", "/SupportCase", JSON, []),
    ("POST", "/submit", JSON, "not JSON"),
    ("POST", "/submit", JSON, ["SupportCase"]),
    ("POST", "/submit", {"Content-Type": "text/plain"}, ["SupportCase", "SC-1042", "Assign case", []]),
    ("POST", "/submit", {"Content-Type": "application/jsonp"}, ["SupportCase", "SC-1042", "Assign case", []]),
    ("POST", "/submit", {"Content-Type": "Application/JSON; charset=utf-8"}, ["SupportCase", "SC-1042", "Close case", []]),
    ("POST", "/submit", JSON, ["SupportCase", "SC-1042", "Assign case", []]),
    ("POST", "/navigate", JSON, FRAME),
    ("POST", "/navigate", JSON, [[], [["submit", "SupportCase", "SC-1042", "Close case"]], *FRAME[2:]]),
    ("POST", "/navigate", JSON, FRAME[:3]),
    ("POST", "/navigate", JSON, [[], [], [["master", 0]], *FRAME[3:]]),
    ("POST", "/navigate", JSON, [[], [], [["master", 65536]], *FRAME[3:]]),
    ("POST", "/navigate", JSON, {"master": 400}),
    ("POST", "/panes", JSON, []),
    ("POST", "/panes", JSON, ["a", [[["master", "a"], [["home", [], "T"]]]], "back", "master", "", [], "F", []]),
    ("POST", "/panes", JSON, ["a", [[["master", "a"], []], [["master", "a"], []]], "back", "master", "", [], "F", []]),
    ("GET", "/SupportCase/SC-1042", {}, None),
    ("POST", "/submit", JSON, ("/MemoCard", "create", {"id": "A/B"}, "first")),
    ("GET", MEMO, {}, None),
    ("POST", "/submit", JSON, (MEMO, "update", {}, "second")),
    ("POST", "/submit", JSON, (MEMO, "delete", {}, "")),
    ("GET", MEMO, {}, None),
]


class PeerHttp(streams.Streams):
    """The generated HTTP, on every other host: the status, the kind and the body Java gives each request."""
    test_standalone = test_connection_limit = test_watch_plan = test_edits = test_router = test_sign_in = \
        test_local_transport = None
    program = HOSTS["java"]

    def command(self, _, *args):
        return [*self.program, *args]

    def offered(self, body, headers):
        """The submission of an offer: <address, operation, a value for some fields, the value of every other>."""
        at, operation, given, other = body
        offer = next(dict(c) for c in self.ask("GET", at, headers, None)[2]["commands"] if dict(c)["operation"] == operation)
        return [*offer["submit"][1:], [[f[0], given.get(f[0], other)] for f in offer["fields"]]]

    def ask(self, method, path, headers, body):
        if isinstance(body, tuple):
            body = self.offered(body, {})
        text = body if body is None or isinstance(body, str) else json.dumps(body)
        with contextlib.closing(HTTPConnection("127.0.0.1", self.port, timeout=45)) as conn:
            conn.request(method, path, text, headers)
            r = conn.getresponse()
            kind, said = r.getheader("Content-Type"), r.read().decode()
            return r.status, kind, json.loads(said) if "json" in kind else said

    def test_requests(self):
        answers = []
        peers = ("rust", "cs", "js", "py")
        for name in ("java", *peers):
            self.program = HOSTS[name]
            shutil.copytree(self.root / "registry", self.root / ("requests-" + name))
            self.start("Host", "requests-" + name, "--http", "0")
            answers.append([self.ask(*request) for request in REQUESTS])
        for request, theirs, *mine in zip(REQUESTS, *answers):
            for name, said in zip(peers, mine):
                with self.subTest(host=name, request=request):
                    self.assertEqual(said, theirs)
        self.assertEqual({a[0] for a in answers[0]}, {200, 400, 403, 404, 405, 409, 415})


if __name__ == "__main__":
    unittest.main()
