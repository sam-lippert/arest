"""Run python -B tools/lean-host/tests/streams.py after building the census and Java host."""

import json
import os
import select
import shutil
import socket
import sqlite3
import subprocess
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from effects import CENSUS, JAVA, ROOT


# One package supplies a disposable registry and two independent copies.
REGISTRY = """
App(.id) is an entity type.
Package Directory is a value type.
Store Directory is a value type.
Serving Status is a value type.
App has Package Directory.
  Each App has exactly one Package Directory.
App has Store Directory.
  Each App has exactly one Store Directory.
App has Serving Status.
  Each App has at most one Serving Status.

App 'one/two +' has Package Directory 'package'.
App 'one/two +' has Store Directory 'first'.
App 'other' has Package Directory 'package'.
App 'other' has Store Directory 'second'.
"""

MEMO = """
Memo Card(.id) is an entity type.
Memo Text is a value type.
Memo Card has Memo Text.
  Each Memo Card has at most one Memo Text.

Turnstile(.id) is an entity type.
Visitor(.id) is an entity type.
Object Type 'Visitor' is declared open-world.
Tally is a value type.
  The data type of Tally is integer.
Turnstile is passed by Visitor.
Turnstile 't1' is passed by Visitor 'v1'.
"""

EVENTS = {"Accept": "text/event-stream"}
ITEM = "/SupportCase/SC-1042"
COMMAND = ["SupportCase", "SC-1042", "Assign case", []]


def compile_desk(root, extra):
    """Build a local scratch app for either the streaming tests or the latency experiment."""
    pkg = root / "package"
    pkg.mkdir()
    (pkg / "package.json").write_text("{}", encoding="utf-8")
    desk = (ROOT / "tools/lean-host/examples/desk/desk.md").read_text(encoding="utf-8")
    (pkg / "desk.md").write_text(desk + "\n" + MEMO + extra, encoding="utf-8")
    env = {k: os.environ[k] for k in ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
           if k in os.environ}
    env.update(AREST_BASE=str(ROOT / "lambda/base"),
               AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS),
               CENSUS_METAMODEL=str(ROOT / "metamodel"), AREST_LOGIN="Reader",
               AREST_MASTER_KEY=os.urandom(32).hex())
    built = subprocess.run([*JAVA, "Compile", pkg, "registry"], cwd=root,
                           env=env, capture_output=True, timeout=300)
    if built.returncode:
        raise RuntimeError(built.stderr[-1800:] + built.stdout[-500:])
    return env


class Streams(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Inherit the build directory's access permissions on Windows.
        cls.root = CENSUS.parent.parent.resolve() / ("streams-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.root)
        cls.env = compile_desk(cls.root, REGISTRY)
        for store in ("first", "second", "standalone", "full", "edits", "watch", "served", "local"):
            shutil.copytree(cls.root / "registry", cls.root / store)

    def command(self, *args):
        return [*JAVA, *args]

    def start(self, *args):
        self.host = subprocess.Popen(self.command(*args), cwd=self.root, env=dict(self.env, AREST_HTTP_PORT="0"),
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                     encoding="utf-8", errors="replace")
        timeout = threading.Timer(180, self.host.kill)
        timeout.start()
        self.addCleanup(timeout.cancel)
        self.addCleanup(self.host.communicate, timeout=25)
        if args[0] == "Host":
            self.addCleanup(self.host.terminate)
        self.port = next((int(line.rsplit(":", 1)[1]) for line in self.host.stderr
                          if "HTTP on 127.0.0.1:" in line), None)
        self.assertIsNotNone(self.port)

    def fetch(self, path, status=200, data=None, **headers):
        with closing(HTTPConnection("127.0.0.1", self.port, timeout=45)) as conn:
            if data is None:
                conn.request("GET", path, headers=headers)
            else:
                conn.request("POST", path, json.dumps(data), {"Content-Type": "application/json"})
            response = conn.getresponse()
            self.assertIn(response.status, status if isinstance(status, tuple) else (status,), path)
            body = response.read()
            return body.decode() if headers.get("Accept") == "text/html" else json.loads(body)

    def subscribe(self, path):
        conn = HTTPConnection("127.0.0.1", self.port, timeout=45)
        self.addCleanup(conn.close)
        conn.request("GET", path, headers=EVENTS)
        response = conn.getresponse()
        self.addCleanup(response.close)
        self.assertEqual(response.status, 200)
        self.assertEqual(response.getheader("Cache-Control"), "no-store")
        self.assertTrue(response.getheader("Content-Type").startswith("text/event-stream"))
        self.assertEqual(self.event(response), "ready")
        return conn, response

    def event(self, response, skip_heartbeats=True):
        for _ in range(5):
            line = response.readline()
            if line == b": keepalive\n":
                self.assertEqual(response.readline(), b"\n")
                if skip_heartbeats:
                    continue
                return "heartbeat"
            self.assertIn(line, (b"event: ready\n", b"event: invalidate\n"))
            self.assertEqual(response.readline(), b"data: {}\n")
            self.assertEqual(response.readline(), b"\n")
            return line[7:-1].decode()
        self.fail("Only heartbeats received")

    def test_standalone(self):
        self.start("Host", "standalone", "--http", "0")
        url = "/events" + ITEM
        self.fetch(url, 403, Origin="https://example.invalid", **EVENTS)
        self.fetch("/events/SupportCase/missing", 404, **EVENTS)
        self.fetch("/submit", 400, [["SupportCase"], "create", [], [["id", ["nested"]]]])
        connection, stream = self.subscribe(url)
        self.fetch("/submit", 409, [*COMMAND[:2], "Close case", []])
        self.fetch("/submit", 200, ["SupportCase", "SC-1043", "Close case", []])
        self.assertEqual(self.event(stream, False), "heartbeat")
        with ThreadPoolExecutor(max_workers=2) as pool:
            requests = [pool.submit(self.fetch, "/submit", (200, 409), COMMAND) for _ in range(2)]
            self.assertCountEqual([r.result()["outcome"] for r in requests], ["committed", "stale"])
        self.assertEqual(self.event(stream), "invalidate")
        self.assertEqual(self.fetch(ITEM)["state"], "Assigned")
        stream.close()
        connection.close()
        _, stream = self.subscribe(url)  # Reconnect starts with a fresh snapshot signal.
        frame = [[], [["submit", *COMMAND[:2], "Close case"]], [["master", 400]], [], [], []]
        self.fetch("/navigate", 200, frame)
        self.assertEqual(self.event(stream), "invalidate")
        self.assertEqual(self.fetch(ITEM)["state"], "Closed")

    def test_local_transport(self):
        """The Swing client draws the same screens from the host in its own process as from one that serves HTTP."""
        self.start("Host", "served", "--http", "0")
        env = dict(self.env, AREST_PORT=str(self.port), AREST_STORE=str(self.root / "local"))
        checked = subprocess.run([*JAVA, "-Djava.awt.headless=true", "TransportCheck"], cwd=self.root, env=env,
                                 capture_output=True, encoding="utf-8", timeout=170)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr[-1800:])
        self.assertEqual(checked.stdout.count("same  "), 5, checked.stdout)

    def test_connection_limit(self):
        self.start("Host", "full", "--http", "0")
        url = "/events" + ITEM
        clients = [self.subscribe(url) for _ in range(32)]
        self.fetch(url, 429, **EVENTS)
        self.assertEqual(self.fetch(ITEM)["state"], "New")
        clients[0][1].close()
        clients[0][0].close()
        # A disconnected reader is detected by a periodic write, even without any commits.
        for _ in range(3):
            self.assertEqual(self.event(clients[-1][1], False), "heartbeat")
        self.subscribe(url)

    def test_watch_plan(self):
        # Compile outside the Java source directory so a test run leaves
        # no generated classes there.
        code = ROOT / "tools/lean-host/tests/WatchCheck.java"
        subprocess.run(["javac", "-encoding", "UTF-8", "-d", self.root, "-cp", JAVA[-1], code],
                       check=True, cwd=self.root, env=self.env, timeout=90)
        jvm = [*JAVA[:-1], str(self.root) + os.pathsep + JAVA[-1]]
        check = subprocess.run([*jvm, "WatchCheck", "watch"], cwd=self.root, env=self.env,
                               timeout=120, capture_output=True)
        self.assertEqual(check.returncode, 0, check.stderr[-1400:])

    def test_edits(self):
        self.start("Host", "edits", "--http", "0")

        def offer(path, operation):
            return next(dict(c) for c in self.fetch(path)["commands"] if dict(c)["operation"] == operation)

        collection = "/MemoCard"
        item = collection + "/A%2FB"
        _, listing = self.subscribe("/events" + collection)
        create = offer(collection, "create")
        fields = [[f[0], "A/B" if f[0] == "id" else "first"] for f in create["fields"]]
        result = self.fetch("/submit", 200, [*create["submit"][1:], fields])
        self.assertEqual(result["path"], ["MemoCard", "A/B"])
        self.assertEqual(self.event(listing), "invalidate")
        _, detail = self.subscribe("/events" + item)
        update = offer(item, "update")
        fields = [[f[0], "second"] for f in update["fields"]]
        self.fetch("/navigate", 200, [[], [update["submit"], *fields], [["master", 400]], [], [], []])
        self.assertEqual(self.event(detail), "invalidate")
        self.assertEqual(offer(item, "update")["fields"][0][2], "second")
        self.fetch("/submit", 409, [*update["submit"][1:], fields])
        self.assertEqual(self.event(detail, False), "heartbeat")
        # A second writer commits a change while a submitted command is waiting.
        # The original witness must be checked after the writer releases the store.
        update = offer(item, "update")
        with closing(sqlite3.connect(self.root / "edits/store.db", timeout=0.2)) as db, \
                closing(HTTPConnection("127.0.0.1", self.port, timeout=30)) as request:
            db.execute("BEGIN IMMEDIATE")
            changed = db.execute('UPDATE "MemoCard" SET "MemoCardHasMemoText" = ? WHERE "MemoCard" = ?',
                                 ("concurrent", "A/B"))
            self.assertEqual(changed.rowcount, 1)
            data = [*update["submit"][1:], [[f[0], "late"] for f in update["fields"]]]
            request.request("POST", "/submit", json.dumps(data), {"Content-Type": "application/json"})
            self.assertEqual(select.select([request.sock], [], [], 0.75)[0], [])
            db.commit()
            response = request.getresponse()
            self.assertEqual(response.status, 409)
            self.assertEqual(json.loads(response.read())["outcome"], "stale")
            self.assertEqual(self.event(detail), "invalidate")
            self.assertEqual(offer(item, "update")["fields"][0][2], "concurrent")
            # Neither a stale command nor a refused command can strand a reservation.
            db.execute("BEGIN IMMEDIATE")
            db.rollback()
            current = offer(item, "update")
            self.fetch("/submit", 422, [*current["submit"][1:], []])
            db.execute("BEGIN IMMEDIATE")
            db.rollback()
        delete = offer(item, "delete")
        result = self.fetch("/submit", 200, [*delete["submit"][1:], []])
        self.assertEqual(result["path"], ["MemoCard"])
        self.assertEqual(self.event(detail), "invalidate")
        self.assertEqual(detail.read(), b"")
        self.assertEqual(self.event(listing), "invalidate")
        self.fetch(item, 404)

    def test_router(self):
        self.env = dict(self.env, AREST_REGISTRY_STORE=str(self.root / "registry"),
                        AREST_REGISTRY=str(self.root / "package"))
        self.start("Router")
        base = "/one%2Ftwo%20%2B"
        url = base + "/events" + ITEM
        self.fetch("/unknown/events", 404, **EVENTS)
        page = self.fetch(base + ITEM, Accept="text/html")
        self.assertIn(f'name="arest-base" content="{base}/"', page)
        self.assertIn("export function createResourceClient", page)
        self.assertNotIn("/* AREST_RESOURCE_CLIENT */", page)
        # Both hosts are ready before measuring whether a sibling's commit is visible.
        self.assertEqual(self.fetch("/other" + ITEM)["state"], "New")
        _, stream = self.subscribe(url)
        self.fetch("/other/submit", 200, COMMAND)
        self.assertEqual(self.event(stream, False), "heartbeat")
        self.assertEqual(self.fetch(base + ITEM)["state"], "New")
        self.fetch(base + "/submit", 200, COMMAND)
        self.assertEqual(self.event(stream), "invalidate")
        # MCP submits use the same reservation and return the same verdict.
        submit = {"app": "one/two +", "args": ["SupportCase", "SC-1042", "Close case", []]}
        self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                                          "params": {"name": "submit", "arguments": submit}}) + "\n")
        self.host.stdin.flush()
        reply = json.loads(self.host.stdout.readline())
        self.assertIn("committed", reply["result"]["content"][0]["text"])
        self.assertEqual(self.event(stream), "invalidate")
        # A count of what the store may lack facts of is of those that are known, and the answer says so.
        ask = {"app": "one/two +", "args": ["what Tally is the count of Visitor where Turnstile 't1' is passed by that Visitor?"]}
        self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 3, "method": "tools/call",
                                          "params": {"name": "query", "arguments": ask}}) + "\n")
        self.host.stdin.flush()
        rows, known = [c["text"] for c in json.loads(self.host.stdout.readline())["result"]["content"]]
        self.assertEqual(json.loads(rows), [["1"]])
        self.assertIn("at least", known)
        # A separate MCP write removes access even though the HTTP listener stays open.
        args = {"app": "one/two +", "args": [[["UserIsAuthorizedForPermissionOnFunction",
                                              "Reader", "read", "SupportCase"]]]}
        self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                                          "params": {"name": "assert", "arguments": args}}) + "\n")
        self.host.stdin.flush()
        reply = json.loads(self.host.stdout.readline())
        self.assertIn("committed", reply["result"]["content"][0]["text"])
        self.assertEqual(self.event(stream), "invalidate")
        self.assertEqual(stream.read(), b"")
        self.fetch(url, 403, **EVENTS)
        self.fetch(base + "/events", 403, **EVENTS)

    def test_sign_in(self):
        """The person the server asks for signs in with no key, in the browser opened for them and nowhere else."""
        class Provider(BaseHTTPRequestHandler):
            def do_GET(self):
                user = {"users API-Key agent": "svc-1", "users API-Key person": "per-1"}.get(self.headers["Authorization"])
                self.send_response(200 if user else 401)
                self.end_headers()
                self.wfile.write(json.dumps({"user": {"id": user, "email": f"{user}@id.example"}} if user else {}).encode())

            def log_message(self, *_):
                pass

        provider = ThreadingHTTPServer(("127.0.0.1", 0), Provider)
        self.addCleanup(provider.server_close)
        self.addCleanup(provider.shutdown)
        threading.Thread(target=provider.serve_forever, daemon=True).start()
        # What stands for the browser writes down the link it is given.
        browser, opened = self.root / ("browser.cmd" if os.name == "nt" else "browser.sh"), self.root / "opened.txt"
        browser.write_text(f'@echo %1>"{opened}"\n' if os.name == "nt" else f'#!/bin/sh\necho "$1" > "{opened}"\n')
        browser.chmod(0o755)
        inherited = self.env
        self.env = dict(inherited, AREST_REGISTRY_STORE=str(self.root / "registry"), AREST_REGISTRY=str(self.root / "package"),
                        AREST_LOGIN_URL=f"http://127.0.0.1:{provider.server_port}/me", AREST_LOGIN="users API-Key agent",
                        AREST_APPROVER="users API-Key person", AREST_BROWSER=str(browser))

        def ask(path, body=None, **headers):
            with closing(HTTPConnection("127.0.0.1", self.port, timeout=45)) as conn:
                if body is not None:
                    headers["Content-Type"] = "application/json"
                conn.request("GET" if body is None else "POST", path, None if body is None else json.dumps(body), headers)
                response = conn.getresponse()
                text = response.read().decode()
                return response.status, json.loads(text) if text else None, response.headers

        self.start("Router")
        page = "/one%2Ftwo%20%2B" + ITEM
        before = ask("/session")[1]
        self.assertEqual((before["signIn"], before["user"], before["open"]), (True, "", True))
        for elsewhere in ("//id.example/x", "http://id.example/x", "/\\id.example", "", "/x\r\nSet-Cookie: a=b"):
            self.assertEqual(ask("/session", {"open": elsewhere})[0], 400, elsewhere)
        self.assertEqual(ask("/session", {"open": page}, Origin="http://id.example")[0], 403)
        self.assertFalse(opened.exists())
        # What asks is told that the page was opened, and is still nobody.
        status, said, headers = ask("/session", {"open": page})
        self.assertEqual((status, said, headers["Set-Cookie"]), (200, {"opened": True}, None))
        self.assertEqual(ask("/session")[1]["user"], "")
        self.assertEqual(ask("/session", {"open": page})[0], 429)
        for _ in range(100):
            if opened.exists() and opened.read_text().strip():
                break
            time.sleep(0.1)
        link = opened.read_text().strip()
        self.assertRegex(link, rf"^http://127\.0\.0\.1:{self.port}/session/[0-9a-f]{{64}}$")
        path = link.split(str(self.port), 1)[1]
        self.assertEqual(ask("/session/" + "0" * 64)[0], 404)
        self.assertEqual(ask(path, {})[0], 405)
        # The link signs in whoever follows it, once, and leads to the page.
        status, _, headers = ask(path)
        self.assertEqual((status, headers["Location"]), (303, page))
        cookie = headers["Set-Cookie"]
        self.assertIn("; HttpOnly; SameSite=Strict; ", cookie)
        self.assertEqual(ask(path)[0], 404)
        mine = ask("/session", Cookie=cookie.split(";")[0])[1]
        self.assertEqual((mine["user"], mine["name"], mine["open"]), ("per-1", "per-1@id.example", False))
        self.assertEqual(ask("/session")[1]["user"], "")
        self.assertEqual(ask("/session", {"key": ""}, Cookie=cookie.split(";")[0])[0], 200)
        self.assertEqual(ask("/session", Cookie=cookie.split(";")[0])[1]["user"], "")
        # A shared server has no one sitting at it, and a bare name is no one's word.
        for without, host in (({"AREST_HTTP_HOST": "arest.example"}, "arest.example"), ({"AREST_APPROVER": "per-1"}, None)):
            with self.subTest(**without):
                self.assertEqual(self.unopened(dict(self.env, **without), host), (False, 404))
        self.env = inherited

    def unopened(self, env, host):
        """Whether another router over the same registry says it can open a page, and what it answers when asked to."""
        router = subprocess.Popen(self.command("Router"), cwd=self.root, env=dict(env, AREST_HTTP_PORT="0"), stdin=subprocess.PIPE,
                                  stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
        try:
            port = next(int(line.rsplit(":", 1)[1]) for line in router.stderr if ": HTTP on " in line)
            named = {"Host": host or f"127.0.0.1:{port}", "Content-Type": "application/json"}
            with closing(HTTPConnection("127.0.0.1", port, timeout=45)) as conn:
                conn.request("GET", "/session", headers=named)
                says = json.loads(conn.getresponse().read())["open"]
            with closing(HTTPConnection("127.0.0.1", port, timeout=45)) as conn:
                conn.request("POST", "/session", json.dumps({"open": "/x"}), named)
                return says, conn.getresponse().status
        finally:
            # A shared server serves on when its input ends.
            router.terminate()
            router.communicate(timeout=25)


COINS = """
Domain 'vault' has Description 'What only its keepers see.'.

Coin(.Name) is an entity type.
Coin is counted.
Access Role 'keeper' is authorized for Permission 'read' on Function 'Coin'.
Access Role 'keeper' is authorized for Permission 'list' on Function 'Coin'.
Access Role 'keeper' is authorized for Permission 'create' on Function 'Coin'.
Access Role 'keeper' is authorized for Permission 'create' on Function 'CoinIsCounted'.
Access Role 'keeper' is authorized for Permission 'update' on Function 'CoinIsCounted'.
Access Role 'keeper' is authorized for Permission 'read' on Function 'DomainIsContainedInDomain'.
Access Role 'keeper' is authorized for Permission 'create' on Function 'DomainIsContainedInDomain'.
User 'agent-1' has Access Role 'keeper'.
User 'agent-1' is authenticated.
User 'person-1' has Access Role 'keeper'.
User 'person-1' is authenticated.
"""


class Elsewhere(unittest.TestCase):
    """An app that another server serves, used through this machine's router as its own apps are."""
    KEYS = {"users API-Key agent": "agent-1", "users API-Key person": "person-1", "users API-Key guest": "guest-1"}

    @classmethod
    def setUpClass(cls):
        cls.root = CENSUS.parent.parent.resolve() / ("elsewhere-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.root)
        with closing(socket.socket()) as probe:
            probe.bind(("127.0.0.1", 0))
            cls.there = probe.getsockname()[1]
        cls.address = f"http://127.0.0.1:{cls.there}/vault"
        registry = os.path.relpath(ROOT / "tools/js-runner/registry", cls.root / "x").replace(os.sep, "/")
        packages = {
            "vault": (COINS, {}),
            "served": ("App 'vault' has Package Directory 'vault'.\nApp 'vault' has Store Directory 'kept'.\n", {"r": "file:" + registry}),
            "named": (f"App 'coins' is served at URL '{cls.address}'.\nApp 'open' is served at URL 'http://apps.example/vault'.\n"
                      "App 'off' is served at URL 'https://apps.example/off'.\nApp 'off' has Serving Status 'suspended'.\n", {"r": "file:" + registry}),
        }
        cls.env = {k: os.environ[k] for k in ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME") if k in os.environ}
        cls.env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                       AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS))
        stores = {"vault": "kept", "served": "there", "named": "here"}
        building = []
        for name, (readings, needs) in packages.items():
            (cls.root / name).mkdir()
            (cls.root / name / "package.json").write_text(json.dumps({"name": name, "dependencies": needs}), encoding="utf-8")
            (cls.root / name / "facts.md").write_text(readings, encoding="utf-8")
            building.append(subprocess.Popen([*JAVA, "Compile", name, stores[name]], cwd=cls.root, env=cls.env,
                                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace"))
        for name, build in zip(packages, building):
            said = build.communicate(timeout=300)[0]
            if build.returncode:
                raise RuntimeError(name + ": " + said[-1800:])

    def setUp(self):
        keys, asked = self.KEYS, self.asked = self.KEYS, []

        class Provider(BaseHTTPRequestHandler):
            def do_GET(self):
                asked.append(self.headers["Authorization"])
                user = keys.get(self.headers["Authorization"])
                self.send_response(200 if user else 401)
                self.end_headers()
                self.wfile.write(json.dumps({"user": {"id": user}} if user else {}).encode())

            def log_message(self, *_):
                pass

        provider = ThreadingHTTPServer(("127.0.0.1", 0), Provider)
        self.addCleanup(provider.server_close)
        self.addCleanup(provider.shutdown)
        threading.Thread(target=provider.serve_forever, daemon=True).start()
        self.env = dict(self.env, AREST_LOGIN_URL=f"http://127.0.0.1:{provider.server_port}/me")
        self.far, _ = self.router("served", "there", AREST_HTTP_PORT=str(self.there))
        self.near, self.port = self.router("named", "here", AREST_HTTP_PORT="0", AREST_LOGIN="users API-Key agent",
                                           AREST_APPROVER="users API-Key person")
        self.write(self.near, {"id": 0, "method": "initialize", "params": {
            "protocolVersion": "2025-06-18", "capabilities": {"elicitation": {}}}})
        json.loads(self.near.stdout.readline())

    def router(self, registry, store, **env):
        router = subprocess.Popen([*JAVA, "Router"], cwd=self.root, env=dict(self.env, AREST_REGISTRY=registry, AREST_REGISTRY_STORE=store, **env),
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
        timeout = threading.Timer(240, router.kill)
        timeout.start()
        self.addCleanup(timeout.cancel)
        self.addCleanup(self.stop, router)
        port = next((int(line.rsplit(":", 1)[1]) for line in router.stderr if ": HTTP on " in line), None)
        self.assertIsNotNone(port)
        threading.Thread(target=router.stderr.read, daemon=True).start()
        return router, port

    @staticmethod
    def stop(router):
        if not router.stdin.closed:
            router.stdin.close()
            router.wait(timeout=60)
            router.stdout.close()

    @staticmethod
    def write(router, message):
        router.stdin.write(json.dumps({"jsonrpc": "2.0", **message}) + "\n")
        router.stdin.flush()

    def call(self, name, app="coins", router=None, **arguments):
        """What a tool of a router answers at its own connection: its first text, and whether it is an error."""
        router = router or self.near
        self.write(router, {"id": 1, "method": "tools/call", "params": {"name": name, "arguments": {"app": app, **arguments}}})
        result = json.loads(router.stdout.readline())["result"]
        return result["content"][0]["text"], result["isError"]

    def visit(self, path, body=None, port=None, **headers):
        with closing(HTTPConnection("127.0.0.1", port or self.port, timeout=90)) as conn:
            headers = {"Accept": "application/json", **({"Content-Type": "application/json"} if body is not None else {}), **headers}
            conn.request("GET" if body is None else "POST", path, None if body is None else json.dumps(body), headers)
            response = conn.getresponse()
            text = response.read().decode()
            return response.status, json.loads(text) if headers["Accept"] == "application/json" else text, response.headers

    def test_an_app_of_another_server(self):
        apps = json.loads(self.call("apps")[0])
        self.assertCountEqual(apps, [["coins", "remote", self.address], ["open", "remote", "http://apps.example/vault"]])
        # A verb is asked there, as the login here, and what it wrote is there.
        said, bad = self.call("assert", args=[[["CoinIsCounted", "c1"]]])
        self.assertEqual((bad, json.loads(said)[0]), (False, "committed"), said)
        self.assertEqual(json.loads(self.call("query", args=["CoinIsCounted"])[0]), [["c1"]])
        self.assertIn("c1", json.dumps(self.visit("/vault/Coin", port=self.there, Authorization="users API-Key person")[1]))
        # What is said in the words of its readings is read there.
        said, bad = self.call("assert", args=["Coin 'c8' is counted."])
        self.assertEqual((bad, json.loads(said)[0]), (False, "committed"), said)
        self.assertEqual(json.loads(self.call("query", args=["what Coin is counted?"])[0]), [["c1"], ["c8"]])
        said, bad = self.call("retract", args=["Coin 'c8' is counted."])
        self.assertEqual((bad, json.loads(said)[0]), (False, "committed"), said)
        self.assertEqual(json.loads(self.call("query", args=["Coin 'c8' is counted?"])[0]), "no")
        # A cell of it is there too, and its pages lead to its own.
        said, bad = self.call("assert", args=[[["DomainIsContainedInDomain", "coffer", "vault"]]])
        self.assertEqual((bad, json.loads(said)[0]), (False, "committed"), said)
        said, bad = self.call("assert", cell="coffer", args=[[["CoinIsCounted", "c9"]]])
        self.assertEqual((bad, json.loads(said)[0]), (False, "committed"), said)
        self.assertEqual([json.loads(self.call("query", args=["CoinIsCounted"], **at)[0]) for at in ({}, {"cell": "coffer"})],
                         [[["c1"]], [["c9"]]])
        self.assertTrue(self.call("query", cell="chest", args=["CoinIsCounted"])[1])
        for port, name, key in (self.there, "vault", "person"), (self.port, "coins", "guest"):
            place, signed = f"/{name}%2Fcoffer/", {"Authorization": "users API-Key " + key}
            self.assertIn(f'name="arest-base" content="{place}"', self.visit(place + "Coin", port=port, Accept="text/html", **signed)[1])
            self.assertEqual("c9" in json.dumps(self.visit(place + "Coin", port=port, **signed)[1]), key == "person")
        # It is compiled there, and nothing is sent to a server whose address others on the way could read.
        for tool in "apps_check", "apps_compile":
            said, bad = self.call(tool)
            self.assertTrue(bad and self.address in said, said)
        said, bad = self.call("query", app="open", args=["CoinIsCounted"])
        self.assertTrue(bad and "https" in said, said)
        self.assertEqual(self.visit("/open/Coin")[0], 502)
        # The page is this router's own, over what that server shows whoever asks.
        page = self.visit("/coins/Coin", Accept="text/html")[1]
        self.assertIn('name="arest-base" content="/coins/"', page)
        self.assertNotIn("c1", json.dumps(self.visit("/coins/Coin")[1]))
        self.assertEqual(self.visit("/coins/%2e%2e/session")[0], 400)
        for guest in ("/coins/Coin", None), ("/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {
                "name": "query", "arguments": {"app": "coins", "args": ["CoinIsCounted"]}}}):
            self.assertNotIn("c1", json.dumps(self.visit(*guest, Authorization="users API-Key guest")[1]))
        # A person who signs in here with their own key is that person there, and their screen shows what changes there.
        signed = {"Cookie": self.visit("/session", {"key": "person"})[2]["Set-Cookie"].split(";")[0]}
        listed = self.visit("/coins/Coin", **signed)[1]
        self.assertIn("c1", json.dumps(listed))
        create = next(c for c in map(dict, listed["commands"]) if c["operation"] == "create")
        with closing(HTTPConnection("127.0.0.1", self.port, timeout=45)) as watching:
            watching.request("GET", "/coins/events/Coin", headers={"Accept": "text/event-stream", **signed})
            stream = watching.getresponse()
            self.assertEqual(stream.status, 200)
            told = (line.decode().strip() for line in stream)
            self.assertEqual(next(line for line in told if line.startswith("event:")), "event: ready")
            fields = [[key, {"CoinIsCounted": "T"}.get(key, "c2")] for key, *_ in create["fields"]]
            status, done, _ = self.visit("/coins/submit", [*create["submit"][1:], fields], **signed)
            self.assertEqual((status, done["outcome"]), (200, "committed"), done)
            self.assertEqual(next(line for line in told if line.startswith("event:")), "event: invalidate")
            self.assertEqual(self.visit("/coins/submit", [*create["submit"][1:], fields])[0], 401)
            # The person this router asks is asked for a fact of that app, and it is written there as theirs.
            self.write(self.near, {"id": 7, "method": "tools/call", "params": {"name": "request_fact", "arguments": {
                "app": "coins", "fact": ["CoinIsCounted", "c3"], "why": "it was found"}}})
            asked = json.loads(self.near.stdout.readline())
            self.assertEqual(asked.get("method"), "elicitation/create", asked)
            self.write(self.near, {"id": asked["id"], "result": {"action": "accept", "content": {"approve": True}}})
            result = json.loads(self.near.stdout.readline())["result"]
            self.assertFalse(result["isError"], result)
            self.assertEqual(next(line for line in told if line.startswith("event:")), "event: invalidate")
            # When that server stops, the stream ends, and a call says that no answer came.
            self.stop(self.far)
            self.assertEqual([line for line in told if line.startswith("event:")], [])
        said, bad = self.call("query", args=["CoinIsCounted"])
        self.assertTrue(bad and self.address in said, said)
        self.assertNotIn("API-Key", said)


if __name__ == "__main__":
    unittest.main()
