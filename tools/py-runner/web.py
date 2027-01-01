"""The generated HTTP of one app, a peer of tools/js-runner/http.js: a path is a resource (verb:resource), POST submit,
navigate and panes are their verbs. The app owns the addresses, the offers and every write's verdict, and lambda/base says
which verb a request asks and what is answered. Only HTTP itself is read here. One request is answered at a time, one to a
connection. There are no event streams: events/<path> is refused, and the viewer reads a resource again when it is asked to.
"""

from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
import re
import sys
from urllib.parse import unquote_to_bytes

import wire
from arest import DEFS, Ev

JSON, HTML = "application/json; charset=utf-8", "text/html; charset=utf-8"
BODY_CAP = 1 << 20
HEADERS = {
    "Vary": "Accept", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff",
    "Cross-Origin-Resource-Policy": "same-origin",
    "Content-Security-Policy": "default-src 'none'; connect-src 'self'; style-src 'unsafe-inline'; "
    "script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'"}


def viewer():
    """The browser's viewer, with its client in it."""
    beside = Path(__file__).resolve().parents[1] / "java-runner"
    page, client = ((beside / name).read_bytes().decode("utf-8") for name in ("browser.html", "resource-client.mjs"))
    return page.replace("/* AREST_RESOURCE_CLIENT */", client)


def error(status):
    return int(status), JSON, wire.write({"status": str(status)})


def segment(raw):
    """A path segment is not a form field: a literal + remains +, and %2F stays part of the identifier."""
    if re.search("%(?![0-9A-Fa-f]{2})", raw):
        raise ValueError("not a segment")
    text = unquote_to_bytes(raw).decode("utf-8")
    if text == "" or re.search("[\x00-\x1f\x7f]", text):
        raise ValueError("not a segment")
    return text


def answer(host, method, path, accept, kind, text):
    """The status, the content type and the text that answer a request, its path as sent without the first slash."""
    if path == "events" or path.startswith("events/"):
        return error(404)
    try:
        at = tuple(segment(s) for s in path.split("/")) if path else ()
    except ValueError:
        return error(400)
    body = ""
    if method == "POST":
        try:
            body = wire.parse(text)
        except (ValueError, RecursionError):
            pass  # what is no JSON has none of the shapes
    asked = Ev("http:asked", (method, at, kind, body))
    if len(asked) == 1:
        return error(asked[0])
    verb, args, _, absent = asked
    if f"verb:{verb}" not in DEFS:
        return error(absent)
    out = host.invoke(verb, args)
    status, shown, value = Ev("http:answered", (host.database, host.login, accept, asked, out))
    return (int(status), HTML, viewer()) if shown == "page" else (int(status), JSON, wire.write(dict(value) if shown == "object" else value))


class Handler(BaseHTTPRequestHandler):
    timeout = 10

    def local(self):
        """A loopback binding alone lets a browser send requests on behalf of an unrelated site."""
        said = lambda name: [v.strip().lower() for v in self.headers.get_all(name, [])]
        at, origin = said("host"), said("origin")
        here = "http://" + "".join(at)
        return (len(at) == 1 and re.fullmatch(rf"(localhost|127\.0\.0\.1|\[::1\])(:{self.server.server_port})?", at[0]) is not None
                and said("sec-fetch-site")[:1] in ([], ["same-origin"], ["none"]) and origin in ([], [here])
                and all(r.startswith(here + "/") for r in said("referer")[:1]))

    def read(self):
        """The body, or the status that refuses it: one whose length is not said once, plainly, has no end that is known."""
        if self.headers.get_all("transfer-encoding"):
            return 411
        said = self.headers.get_all("content-length", [])
        if len(said) > 1 or not all(re.fullmatch("[0-9]+", n) for n in said):
            return 400
        size = int(said[0]) if said else 0
        if size > BODY_CAP:
            return 413
        try:
            return self.rfile.read(size).decode("utf-8")
        except UnicodeDecodeError:
            return 400

    def respond(self):
        target = self.path.split("?")[0]
        text = self.read()
        if not self.local():
            status, kind, said = error(403)
        elif type(text) is int:
            status, kind, said = error(text)
        elif not target.startswith("/") or target.startswith("//"):
            status, kind, said = error(400)
        else:
            try:
                status, kind, said = answer(self.server.app, self.command, target[1:], self.headers.get("accept", ""),
                                            self.headers.get("content-type", ""), text)
            except Exception as e:
                # the caller is told no more than that; the operator reads why
                print(f"host: {self.command} {target}: {str(e)[:600]}", file=sys.stderr)
                status, kind, said = error(500)
        out = said.encode("utf-8", errors="backslashreplace")
        self.send_response(status)
        for name, value in HEADERS.items():
            self.send_header(name, value)
        if status == 405:
            self.send_header("Allow", "GET, POST" if target in ("/navigate", "/submit", "/panes") else "GET")
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(out)

    do_GET = do_POST = do_HEAD = do_PUT = do_PATCH = do_DELETE = do_OPTIONS = respond

    def version_string(self):
        return "arest"

    def log_message(self, *_):
        pass


def listen(host, port):
    server = HTTPServer(("127.0.0.1", port), Handler)
    server.app = host
    print(f"host: HTTP on 127.0.0.1:{server.server_port}", file=sys.stderr, flush=True)
    server.serve_forever()
