"""Exercise desktop event subscribers against a disposable loopback service."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import subprocess
import threading


HERE = Path(__file__).resolve().parent
FRAME = (HERE / 'frame.json').read_text(encoding='utf-8')


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path != '/demo/events/Record/42' or self.headers.get('Accept') != 'text/event-stream':
            return self.send_error(404)
        self.send_response(200)
        self.send_header('Content-Type', 'text/event-stream; charset=utf-8')
        self.end_headers()
        self.wfile.write(b'event: ready\ndata: {}\n\n')
        self.wfile.flush()
        if self.server.first.wait(timeout=15):
            self.wfile.write(b': keepalive\n\nevent: invalidate\ndata: {}\n\n')
            self.wfile.flush()
            self.server.done.wait(timeout=20)

    def do_POST(self):
        if self.path != '/demo/navigate':
            return self.send_error(404)
        request = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        self.server.reads.append(request[1])
        frame = FRAME
        if self.server.first.is_set():
            frame = frame.replace('"revision","a"', '"revision","b"').replace('"first"', '"changed"')
        payload = frame.encode()
        self.send_response(200)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)
        self.server.first.set()


def run(cmd):
    with ThreadingHTTPServer(('127.0.0.1', 0), Handler) as server:
        server.reads = []
        server.first, server.done = threading.Event(), threading.Event()
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            url = f'http://127.0.0.1:{server.server_port}/demo'
            subprocess.run(cmd, cwd=HERE.parent, env=dict(os.environ, AREST_SERVE=url),
                           timeout=45, check=True)
            if server.reads != [['Record', '42'], ['Record', '42']]:
                raise AssertionError(f'Expected two resource reads, got {server.reads}')
        finally:
            server.done.set()
            server.shutdown()


if __name__ == '__main__':
    run(['pwsh', '-NoProfile', '-STA', '-File', 'checks/Check.ps1', '-Events'])
    run(['java', '-Djava.awt.headless=true', '-cp', 'obj/native-check',
         'GuiCheck', 'checks/frame.json', '--events'])
