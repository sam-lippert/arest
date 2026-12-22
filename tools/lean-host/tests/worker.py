"""Check that the Worker (tools/workers-host) serves a store the core built as the Java host does, and calls outside.

Run python -B tools/lean-host/tests/worker.py after building readings-census and the Java host. wrangler runs the
Worker on this machine: AREST_WRANGLER names the program where it is not on PATH.
"""

import json
import os
import shutil
import signal
import socket
import subprocess
import sys
import threading
import time
import unittest
from contextlib import closing
from http.client import HTTPConnection

import effects
import hosts
from effects import ROOT

WORKER = ROOT / "tools/workers-host"
WRANGLER = shutil.which(os.environ.get("AREST_WRANGLER", "wrangler"))
TOKENS = {"IMPORT_TOKEN": "import", "CALLER_TOKEN": "front"}
FRONT = {"Authorization": "Bearer front"}


class Served:
    """A store served by the Worker."""

    def serve(self, store, **secrets):
        """Run the Worker and import the store, a part at a time."""
        self.assertTrue(WRANGLER, "wrangler is not installed")
        subprocess.run([sys.executable, "-I", WORKER / "dump.py", store, self.root / "parts"], check=True, capture_output=True)
        with socket.socket() as free:
            free.bind(("127.0.0.1", 0))
            self.port = free.getsockname()[1]
        given = [f"--var={k}:{v}" for k, v in {**TOKENS, **secrets}.items()]
        with open(self.root / "worker.log", "wb") as log:
            self.worker = subprocess.Popen(
                [WRANGLER, "dev", "--local", "--ip", "127.0.0.1", "--port", str(self.port), "--inspector-port", "0",
                 "--persist-to", str(self.root / "kept"), *given],
                cwd=WORKER, env={**os.environ, "WRANGLER_SEND_METRICS": "false", "CI": "1"},
                stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=os.name != "nt")
        self.addCleanup(self.stop)
        for _ in range(120):
            time.sleep(1)
            try:
                if self.plain("GET", "/_arest/import", None, {})[0] == 401:
                    break
            except OSError:
                self.assertIsNone(self.worker.poll(), self.log())
        else:
            self.fail(self.log())
        for i, part in enumerate(sorted((self.root / "parts").iterdir())):
            where = "/_arest/import" + ("?first=1" if i == 0 else "")
            status, said = self.plain("POST", where, part.read_bytes(), {"Authorization": "Bearer import"})
            self.assertEqual(status, 200, said + self.log())

    def plain(self, method, path, data, headers):
        with closing(HTTPConnection("127.0.0.1", self.port, timeout=120)) as conn:
            conn.request(method, path, data, headers)
            reply = conn.getresponse()
            return reply.status, reply.read().decode()

    def log(self):
        return (self.root / "worker.log").read_text(encoding="utf-8", errors="replace")[-3000:]

    def stop(self):
        # wrangler starts the runtime as a program of its own
        if os.name == "nt":
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(self.worker.pid)], capture_output=True)
        else:
            os.killpg(self.worker.pid, signal.SIGKILL)
        self.worker.wait(30)


class Http(Served, hosts.PeerHttp):
    """The requests of hosts.py. A Worker is reached by any name it is given, so a foreign Host is no reason to refuse."""

    def test_requests(self):
        requests = [r for r in hosts.REQUESTS if "Host" not in r[2]]
        shutil.copytree(self.root / "registry", self.root / "java")
        self.start("Host", "java", "--http", "0")
        theirs = [self.ask(*request) for request in requests]
        self.serve(self.root / "registry")
        front = {**FRONT, "x-arest-caller": self.env["AREST_LOGIN"]}
        for request, expected in zip(requests, theirs):
            method, path, headers, body = request
            if isinstance(body, tuple):
                body = self.offered(body, front)
            with self.subTest(request=request):
                self.assertEqual(self.ask(method, path, {**headers, **front}, body), expected, self.log())


class Calls(Served, effects.Effects):
    """A call the app makes: sent once, its answer written, and the store read while the reply is awaited."""

    def test_call(self):
        self.mode("live")
        self.call("assert", [["DispatchConcernsParcel", "d1", "p1"], ["ParcelHasParcelCode", "p1", "A{47}"]])
        self.stop_host()
        self.serve(self.store, AREST_MASTER_KEY=self.env["AREST_MASTER_KEY"])
        asked, held = threading.Event(), threading.Event()
        prompt = self.server.RequestHandlerClass.do_POST

        def slow(handler):
            asked.set()
            held.wait(60)
            prompt(handler)

        self.server.RequestHandlerClass.do_POST = slow
        self.addCleanup(setattr, self.server.RequestHandlerClass, "do_POST", prompt)
        self.addCleanup(held.set)

        def ask(method, path, data=None):
            with closing(HTTPConnection("127.0.0.1", self.port, timeout=120)) as conn:
                conn.request(method, path, data and json.dumps(data), {"Content-Type": "application/json"} if data else {})
                reply = conn.getresponse()
                return reply.status, json.loads(reply.read())

        offer = next(o for o in map(dict, ask("GET", "/Dispatch/d1")[1]["actions"]) if o["transition"] == "release parcel")
        release, said = [*offer["submit"][1:], []], []
        both = [threading.Thread(target=lambda: said.append(ask("POST", "/submit", release))) for _ in range(2)]
        for t in both:
            t.start()
        self.assertTrue(asked.wait(60), self.log())
        self.assertEqual(ask("GET", "/Dispatch/d1")[1]["state"], "released")
        held.set()
        for t in both:
            t.join(120)
        self.assertEqual(sorted(status for status, _ in said), [200, 409], said)
        self.assertEqual([c[:2] for c in self.server.calls], [("POST", "/receive")], self.log())
        self.assertEqual(json.loads(self.server.calls[0][2]), {"label": "Parcel A{47}"})
        facts = dict(ask("GET", "/Parcel/p1")[1]["facts"])
        self.assertEqual(facts["ParcelHasReceiptCode"], [["p1", "ok-73"]])
        self.assertEqual(facts["ParcelIsAccepted"], [["p1"]])


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0], *(sys.argv[1:] or ["Http.test_requests", "Calls.test_call"])])
