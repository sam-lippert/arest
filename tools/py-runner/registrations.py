"""The functions the platform registers, a peer of tools/java-runner/Registrations.java: one body for each Function that
metamodel/resolution.md declares with Definition Origin 'registered' and lambda applies, written from its row there.

Each is outside D (a clock, a file, entropy, a database engine), which is why it is registered and not defined (AREST.tex
Def. 9). A body that decides more than its row says is meaning in the host. A cipher and a signature are those of the
package cryptography, and where it is not installed a function that asks one has no answer.
"""

import base64
from datetime import datetime, timezone
import hashlib
import hmac
import http.client
import json
import os
from pathlib import Path
import re
import secrets
import time
from urllib.parse import quote, quote_plus, urlsplit

import storage
from arest import DEFS, LOADED, Bottom, Ev, at, num, register, seq, setting, statements, text, truth

KEY = "AREST_MASTER_KEY"
# how long a request waits for its reply, in seconds
LIMIT = 120


def sha256(octets):
    return hashlib.sha256(octets).digest()


class Registrations:
    def __init__(self, base, store):
        self.base, self.root, self.store = base, Path(base).resolve().parent, store
        two = lambda f: lambda x: f(text(at(x, 0)), text(at(x, 1)))
        for name, f in {
            "clock": lambda _: datetime.now(timezone.utc).isoformat(timespec="milliseconds").replace("+00:00", "Z"),
            "round": rounded,
            "fs:dir": lambda x: tuple(os.listdir(text(x))),
            "fs:read": lambda x: Path(text(x)).read_bytes().decode("utf-8"),
            "fs:mkdir": lambda x: os.makedirs(text(x), exist_ok=True) or x,
            "fs:write": two(written),
            "carrier:cells": lambda x: tuple(("CELL", n, b) for w, n, b in statements(text(x), "carrier text") if w == "DEF"),
            "module:root": lambda _: self.root.as_posix(),
            "module:text": lambda _: LOADED[base].decode("utf-8"),
            "storage:engine": lambda _: "sqlite",
            "crypt:digest": lambda x: sha256(text(x).encode()).hex(),
            "text:base64": lambda x: base64.b64encode(text(x).encode()).decode(),
            "crypt:encrypt": two(lambda key, plain: sealed(key, plain.encode())),
            "crypt:decrypt": two(opened),
            "crypt:verify": verified,
            "crypt:keyed": lambda _: truth(self.key()),
            "crypt:genkey": lambda x: generated(text(x)),
            "env:seal": self.env_seal,
            "hook:seal": lambda x: Ev("hook:write", (self.needed("hook:seal"), at(x, 0), at(x, 1), at(x, 2))),
            "fetch": self.fetch,
            "sqlite:exec": two(self.execute),
            "sqlite:run": self.run,
            "sqlite:query": self.query,
            "sqlite:program": lambda x: storage.program(store, text(at(x, 0)), seq(at(x, 1))),
            "sqlite:data_version": lambda x: store.reader(text(x)).execute("pragma data_version").fetchone()[0],
            "sqlite:scratch": lambda x: storage.scratch(text(at(x, 0)), text(at(x, 1)), seq(at(x, 2))),
            "sqlite:commits": lambda x: storage.commits(text(x)),
            "sqlite:scratch_if": lambda x: storage.scratch_if(*(text(at(x, i)) for i in range(5)), seq(at(x, 5))),
            "sqlite:fresh": lambda x: storage.fresh(store, text(x)),
            "sqlite:install": two(lambda build, path: storage.install(store, build, path)),
            "sqlite:copy": two(lambda source, path: storage.copy(store, source, path)),
            "sqlite:replace": two(lambda build, path: storage.replace(store, build, path)),
        }.items():
            register(name, f)

    # ---- the key ----------------------------------------------------------------------------------------------------

    def key(self):
        """The AREST_MASTER_KEY line of the .env in the app's own package (app:package), else the environment's, else that
        line of the .env beside the lambda, a dev key kept on disk as plain text. Never printed."""
        own = key_in(text(Ev("app:package", ""))) if "app:package" in DEFS else ""
        return own or setting(KEY) or key_in(self.root)

    def needed(self, name):
        key = self.key()
        if not key:
            raise Bottom(f"{name}: there is no {KEY} to seal a value with")
        return key

    def env_seal(self, x):
        """The value a package's .env holds at a place, sealed under this host's key."""
        path, start, size = text(at(x, 0)), int(text(at(x, 1))), int(text(at(x, 2)))
        if os.path.basename(path) != ".env":
            raise Bottom("env:seal reads a file named .env and no other: " + path)
        held = Path(path).read_bytes()
        if start < 1 or size < 0 or held[start - 1:start] != b"'" or held[start + size:start + size + 1] != b"'":
            raise Bottom(f"env:seal: {path} is not as it was compiled from; compile the app again")
        return sealed(self.needed("env:seal"), held[start:start + size].replace(b"''", b"'"))

    # ---- the database -----------------------------------------------------------------------------------------------

    def execute(self, path, statement):
        with self.store.write(path) as db:
            storage.execute(db, statement)
        return path

    def run(self, x):
        """One statement over each row, and how many there were."""
        statement, given = text(at(x, 1)), seq(at(x, 2))
        with self.store.write(text(at(x, 0))) as db:
            for n, row in enumerate(given, 1):
                try:
                    db.execute(statement, storage.bound(seq(row)))
                except storage.sqlite3.Error as e:
                    raise Bottom(f"{e} -- row {n} of {len(given)}") from None
        return len(given)

    def query(self, x):
        statement = text(at(x, 1))
        try:
            return storage.rows(self.store.reader(text(at(x, 0))), statement, seq(at(x, 2)), False)
        except (storage.sqlite3.Error, Bottom) as e:
            raise Bottom(f"sqlite:query: {e} -- " + statement[:300].replace("\n", " ")) from None

    # ---- fetch ------------------------------------------------------------------------------------------------------

    def fetch(self, x):
        """A request the core wrote, a JSON object, sent once with no redirect followed, after so many milliseconds where a
        wait is given. The credential is <header, encoding, the connection's Secret Reference as the store holds it>, or
        none, and is opened here and nowhere else. Where no answer came the status is 0 and the text says why: "not sent: "
        where this host cannot send the request, "not reached: " where no connection was made, else it may have arrived.
        Nothing answered quotes the credential."""
        url = ""
        try:
            request = json.loads(text(at(x, 0)), parse_int=str, parse_float=str)
            if type(request) is not dict:
                raise NotSent("the request is not a JSON object")
            address = spelled(request.get("address"))
            query = "&".join(f"{formed(n)}={formed(v)}" for n, v in members(request.get("params")) if v is not None)
            url = address + (("&" if "?" in address else "?") + query if query else "")
            headers = [[spelled(n), "" if v is None else spelled(v)] for n, v in members(request.get("headers"))]
            hidden, said = self.credential(headers, *map(text, seq(at(x, 1))))
            body = request.get("body")
            body = None if body is None or body == "" else spelled(body).encode()
            if body is not None and not any(n.lower() == "content-type" for n, _ in headers):
                headers.append(["Content-Type", "text/plain;charset=UTF-8"])
            method = request.get("method")
            link = prepared("GET" if method is None else spelled(method), url, headers, body)
        except (json.JSONDecodeError, Bottom):
            return "0", "not sent: the request is not JSON", url
        except NotSent as e:
            return "0", f"not sent: {e}", url
        time.sleep(int(text(x[2])) / 1000 if len(x) > 2 else 0)
        try:
            try:
                link.connect()
            except OSError as e:
                return "0", f"not reached: {type(e).__name__}: {e}", url
            link.endheaders(body)
            reply = link.getresponse()
            status, answer = str(reply.status), reply.read().decode("utf-8-sig", "replace")
        except (OSError, http.client.HTTPException) as e:
            status, answer = "0", f"{type(e).__name__}: {e}"
        finally:
            link.close()
        for plain in hidden:
            answer = answer.replace(plain, said)
        return status, answer, url

    def credential(self, headers, name="", encoding="", said=""):
        """The credential opened into its header: what no answer may quote, and what stands for it."""
        if said in ("", "#"):
            return [], ""
        key = self.key()
        if not key:
            raise NotSent(f"this host holds no {KEY} to open the connection's Secret Reference")
        try:
            secret = plain = opened(key, said)
        except Bottom:
            raise NotSent(f"the connection's Secret Reference does not open under this host's {KEY}") from None
        if encoding == "base64":
            plain = base64.b64encode(plain.encode()).decode()
        elif encoding not in ("", "#"):
            raise NotSent(f"the credential encoding the connection declares, {encoding}, is not one written")
        named = [h for h in headers if h[0].lower() == name.lower()]
        for h in named:
            h[1] = f"{h[1]} {plain}" if h[1] else plain
        if not named:
            headers.append([name, plain])
        return [s for s in (plain, secret) if s], said


class NotSent(Exception):
    pass


def members(v):
    return [m for m in v if type(m) is list and len(m) == 2] if type(v) is list else []


def spelled(v):
    return ("true" if v else "false") if type(v) is bool else v if type(v) is str else json.dumps(v)


def formed(v):
    """A value as a form writes it, as java.net.URLEncoder does."""
    return quote_plus(spelled(v), safe="*").replace("~", "%7E")


def prepared(method, url, headers, body):
    """The connection a request goes out on, with the request written and nothing sent."""
    try:
        to = urlsplit(quote(url, safe="%/:?#[]@!$&'()*+,;=~"))
        kind = {"http": http.client.HTTPConnection, "https": http.client.HTTPSConnection}[to.scheme]
        if not to.hostname:
            raise ValueError
        link = kind(to.hostname, to.port, timeout=LIMIT)
        link.putrequest(method, (to.path or "/") + ("?" + to.query if to.query else ""))
        for name, value in {n.lower(): (n, v) for n, v in headers}.values():
            link.putheader(name, value.encode("latin-1"))
        if body is not None or method in ("POST", "PUT", "PATCH"):
            link.putheader("Content-Length", str(len(body or b"")))
        return link
    except (KeyError, ValueError, http.client.HTTPException):
        # what refuses a header may quote its value, which may be the credential
        raise NotSent("invalid HTTP request") from None


# ---- a number, a file -----------------------------------------------------------------------------------------------

def rounded(x):
    """<x, s> to x at scale s, half away from zero."""
    v, scale = at(x, 0), at(x, 1)
    if type(v) is not int or type(scale) is not int:
        raise Bottom("round of a non-number")
    if scale >= 0:
        return v
    # a 64-bit number is under half of 10^20, so it rounds to 0 there and beyond
    unit = 10 ** min(-scale, 20)
    near = (abs(v) * 2 + unit) // (2 * unit) * unit
    return num(near if v >= 0 else -near)


def written(path, source):
    """Written beside itself and moved in, so that a reader never meets half of it."""
    Path(path + ".build").write_bytes(source.encode())
    os.replace(path + ".build", path)
    return path


# ---- keys, ciphers and signatures -----------------------------------------------------------------------------------

LINE = re.compile(rf"^\s*{KEY}\s*=(.*)$", re.M)


def key_in(folder):
    path = Path(folder, ".env")
    for line in LINE.finditer(path.read_text("utf-8")) if path.exists() else ():
        v = line[1].strip()
        return v[1:-1] if len(v) > 1 and v[0] == v[-1] and v[0] in "'\"" else v
    return ""


def generated(path):
    """A new key appended to a .env, never answered, and its fingerprint. Refused where a key is set or in the file."""
    held = Path(path).read_text("utf-8") if os.path.exists(path) else ""
    if setting(KEY) or LINE.search(held):
        raise Bottom(f"crypt:genkey refuses: {KEY} is already in " + ("the environment" if setting(KEY) else path))
    key = base64.b64encode(secrets.token_bytes(32)).decode()
    with open(path, "a", encoding="utf-8", newline="\n") as file:
        file.write(("" if held == "" or held.endswith("\n") else "\n") + f"{KEY}={key}\n")
    return sha256(key.encode()).hex()[:12]


def cryptography():
    try:
        import cryptography.hazmat.primitives.ciphers.aead
        import cryptography.hazmat.primitives.asymmetric.ec
        import cryptography.hazmat.primitives.asymmetric.padding
        import cryptography.hazmat.primitives.asymmetric.rsa
        import cryptography.hazmat.primitives.asymmetric.utils
    except ImportError:
        raise Bottom("this host has no cipher: Python's package cryptography is not installed") from None
    return cryptography.hazmat.primitives


def sealed(key, plain):
    """AES-256-GCM under the SHA-256 of the key's text, as one text: base64 of iv (12), tag (16) and ciphertext. The iv is
    drawn from the key and the text, so that one text is one ciphertext."""
    iv = hmac.digest(sha256(("iv " + key).encode()), plain, "sha256")[:12]
    made = cryptography().ciphers.aead.AESGCM(sha256(key.encode())).encrypt(iv, plain, None)
    return base64.b64encode(iv + made[-16:] + made[:-16]).decode()


def opened(key, said):
    cipher = cryptography().ciphers.aead.AESGCM(sha256(key.encode()))
    try:
        held = base64.b64decode(said)
        return cipher.decrypt(held[:12], held[28:] + held[12:28], None).decode("utf-8")
    except Exception as e:
        raise Bottom(f"crypt:decrypt: {type(e).__name__}") from None


def octets(s):
    """What base64url says without padding, and no other writing of it."""
    held = base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))
    if base64.urlsafe_b64encode(held).rstrip(b"=").decode() != s:
        raise ValueError
    return held


def whole(s):
    """A number, where its octets are as few as it takes."""
    held = octets(s)
    if held[0] == 0:
        raise ValueError
    return int.from_bytes(held)


def verified(x):
    """Whether the signature is the text's under the public key, by RS256 or ES256, the key a JSON Web Key's text and the
    signature in base64url, as a signed token and its issuer write them (RFC 7515, 7517, 7518). A malformed signature is
    none, and so is any under a key the algorithm does not take."""
    algorithm, key, signed, signature = (text(at(x, i)) for i in range(4))
    if algorithm not in ("RS256", "ES256"):
        raise Bottom("crypt:verify: this host knows no algorithm " + algorithm)
    known = cryptography()
    asymmetric, hashed = known.asymmetric, known.hashes.SHA256()
    try:
        key, signature, signed = json.loads(key), octets(signature), signed.encode()
        if algorithm == "RS256":
            n, e = whole(key["n"]), whole(key["e"])
            if key["kty"] != "RSA" or not 2048 <= n.bit_length() <= 8192:
                return "F"
            asymmetric.rsa.RSAPublicNumbers(e, n).public_key().verify(signature, signed, asymmetric.padding.PKCS1v15(), hashed)
            return "T"
        a, b = octets(key["x"]), octets(key["y"])
        if key["kty"] != "EC" or key["crv"] != "P-256" or not len(a) == len(b) == 32 or len(signature) != 64:
            return "F"
        ec = asymmetric.ec
        point = ec.EllipticCurvePublicNumbers(int.from_bytes(a), int.from_bytes(b), ec.SECP256R1()).public_key()
        pair = int.from_bytes(signature[:32]), int.from_bytes(signature[32:])
        point.verify(asymmetric.utils.encode_dss_signature(*pair), signed, ec.ECDSA(hashed))
        return "T"
    except Exception:
        return "F"
