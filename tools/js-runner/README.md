# js-runner: the JavaScript host

## Boot from FORML source

From the repository root, run the following with Node or substitute Bun.

```powershell
node tools/js-runner/cold.js metamodel/core.md -- seed
node tools/js-runner/cold.js metamodel -- inventory
node tools/js-runner/cold.js metamodel -- member FactTypeHasArity RoleHasPositionInReading 3
node tools/js-runner/cold.js metamodel tools/js-runner-tests/fixtures/cold-turnstile.md -- rows ObjectTypeInstanceIsCurrentlyInStatus
node tools/js-runner/cold.js metamodel tools/js-runner-tests/fixtures/cold-turnstile.md -- rows ObjectTypeInstanceHasPassedTransition
node --test tools/js-runner-tests/cold-boot.test.js
```

The host reads files and runs the lambda evaluator without registrations.
Each call builds a fresh in-memory snapshot. No package installation, Lean
export or database is required. Pass source paths in declaration order.
A directory contributes its top-level Markdown files in filename order.

`seed` returns the self-description. Use the full metamodel for the
remaining commands. `inventory` lists the derivation modes, `rows` reads
a relation and `member` tests a tuple. `program` emits the complete
admitted descriptors and rules, including entered data, for reuse with
[kernel-query.js](kernel-query.js). Treat it like the original population.
See [the bootstrap notes](../lean-host/MICROKERNEL.md) for the checks
and the differences from the independent Lean census.

## Measured grids

An app can say its grids as facts, with the [monoview readings](../monoview/readings).
The [layout adapter](layout.js) reads those facts from the app's answers and
asks the target for the sizes of its children. [lambda/layout](../../lambda/layout)
determines the constraints, both measurement passes and the resulting frames,
the same for every target. See the [field example](../monoview/README.md) for
the callback and the checks an agent can use without a display.

## Serve one app

`host.js` serves a store the core built (`java Compile`, see the
[Java runner](../java-runner/README.md)), with the answers the Java `Host`
gives. Bun runs it, and so does Node from 22.16, each with its own SQLite. From this directory:

```sh
bun host.js <store directory>                        # MCP on stdio, or node host.js, and so below
bun host.js <store directory> --call <tool> <json>   # one call, answered on stdout
bun host.js <store directory> --http 8787            # the generated HTTP and the browser's viewer, on loopback
bun host.js <store directory> --mcp 8788             # MCP over HTTP, for a client elsewhere
```

- `host.js` loads `lambda/base`, the driver of the store (`lambda/sqlite`) and
  the store's `app.lam`, and applies their definitions. It decides nothing about an answer.
- `wire.js` reads JSON as the core's objects and writes them back. A number
  keeps every digit it was sent with.
- `http.js` is the generated HTTP surface and its event streams.
- `mcp.js` is MCP over HTTP.
- `storage.js` answers the `sqlite:*` registrations over a file, or over a
  Durable Object's database for the [Worker](../workers-host/README.md).
- `registrations.js` sends a call outside from another thread (`send.js`) and
  waits for the reply. Where a host can't wait, `settled` applies the verb again
  once the reply is in (`reply.js`).

`AREST_LOGIN` names the caller. `AREST_BASE` names another `lambda/base`, and
`AREST_DRIVER` another driver.

`--mcp` is for a tunnel or a proxy that others can reach. It listens on
loopback and answers only `POST /mcp`, for a client that sends
`Authorization: Bearer <AREST_MCP_TOKEN>`, as the caller `AREST_LOGIN`. It
doesn't start unless both are set and the token has at least 32 characters. The
tools are the verbs that judge a call by its caller's grants, so the client can
read and write what that User may and no more. The
[Worker's README](../workers-host/README.md#mcp) says which those are.

[hosts.py](../lean-host/tests/hosts.py) holds this host, the
[C# host](../cs-runner/README.md) and the [Rust hosts](../rust-host/README.md)
to Java's answers and to the database it leaves.

## The files

A host brings Backus's primitives, the registrations `metamodel/resolution.md` declares, and a way in; everything else
is lambda. There is no memo and no twin here: a strategy a host keeps is one every other host must keep too, so speed
belongs in lambda.

- `arest.js`: the vocabulary and the strict mu. Lambda is read as what it is in JS: `DEF`, `A`, `N`, `K`, `PHI` and `S`
  are bound to this host's functions. `K` takes one element, as the Java reader has it. A number is a 64-bit integer
  (a BigInt held to 64 bits, as Java's Long is).
- `registrations.js`: one body per registered Function lambda applies: the clock, `round`, the files, the crypt rows,
  `hook:seal`, and the SQLite engine (bun's `bun:sqlite`).
- `registry/`: the readings of the MCP router's own store. The [Java router](../java-runner/README.md) serves it, and
  a machine's own registry package names it among its dependencies.

A credential login (`AREST_LOGIN_URL`) is the Java host's; this one does not start with one.
