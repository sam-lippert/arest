"""Run python -B tools/lean-host/tests/streams.py after building the census and Java host."""

import json
import os
import select
import shutil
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


if __name__ == "__main__":
    unittest.main()
