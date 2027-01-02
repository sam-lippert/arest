# py-runner: the Python host

`host.py` serves a store the core built (`java Compile`, see the [Java runner](../java-runner/README.md)), with the answers
the Java `Host` gives. It asks for Python 3.12 or later and no package, but for
[cryptography](https://pypi.org/project/cryptography/) where a value is sealed or opened or a signature is checked. Without
it those functions have no answer, and everything else is served. From this directory:

```sh
python host.py <store directory>                        # MCP on stdio
python host.py <store directory> --call <tool> <json>   # one call, answered on stdout
python host.py <store directory> --http <port>          # the app's pages on 127.0.0.1, 0 for any free port
```

`AREST_LOGIN` names the caller. `AREST_BASE` names another `lambda/base`, and `AREST_DRIVER` another driver of the store
than `lambda/sqlite`.

- `arest.py`: the vocabulary and the strict mu, and the reader of a file of definitions. A number is an `int` held to 64
  bits, a text a `str` and a sequence a `tuple`.
- `registrations.py`: one body per registered Function that `metamodel/resolution.md` declares and lambda applies.
- `storage.py`: SQLite as those functions ask it, through Python's own `sqlite3`.
- `wire.py`: JSON as the core's objects, and back.
- `web.py`: HTTP, and no more of a request than that: what one asks and how it is answered are `lambda/base`'s.
- `host.py`: the store's program and database, and the messages.

It decides nothing about an answer, and keeps no memo and no twin. A host is small enough to be read in one sitting, and
this one is the shortest of them. It's the slowest too: it reads each form as it applies it.

[evaluator.py](../lean-host/tests/evaluator.py) holds its evaluator to the proofs' own, and
[hosts.py](../lean-host/tests/hosts.py) holds its answers, and the database it leaves, to Java's. A credential login
(`AREST_LOGIN_URL`) is the Java host's, and this one does not start with one.
