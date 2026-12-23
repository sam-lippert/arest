# js-runner: the thin JS host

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

The [layout adapter](layout.js) prepares an instruction from a source
snapshot and asks the target for the sizes of its children. The shared
lambda determines the constraints, both measurement passes and the
resulting frames. See the [field example](../monoview/README.md) for
the callback and the checks an agent can use without a display.

## Serve one app

`host.js` serves a store the core built (`java Compile`, see the
[Java runner](../java-runner/README.md)), with the answers the Java `Host`
gives. It needs Bun for its SQLite. From this directory:

```sh
bun host.js <store directory>                        # MCP on stdio
bun host.js <store directory> --call <tool> <json>   # one call, answered on stdout
bun host.js <store directory> --http 8787            # the generated HTTP and the browser's viewer, on loopback
bun host.js <store directory> --mcp 8788             # MCP over HTTP, for a client elsewhere
```

- `host.js` loads `lambda/base` and the store's `app.lam` and applies their
  definitions. It decides nothing about an answer.
- `wire.js` reads JSON as the core's objects and writes them back. A number
  keeps every digit it was sent with.
- `http.js` is the generated HTTP surface and its event streams.
- `mcp.js` is MCP over HTTP.
- `storage.js` answers the `sqlite:*` registrations over a file, or over a
  Durable Object's database for the [Worker](../workers-host/README.md).
- `registrations.js` sends a call outside from another thread (`send.js`) and
  waits for the reply. Where a host can't wait, `settled` applies the verb again
  once the reply is in (`reply.js`).

`AREST_LOGIN` names the caller. `AREST_BASE` names another `lambda/base`.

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

## Registered hosts

A peer of `tools/java-runner`, written from the same rows. A host brings Backus's primitives, the registrations
`metamodel/resolution.md` declares, and a way in; everything else is lambda. There is no memo and no twin here: a
strategy a host keeps is one every other host must keep too, so speed belongs in lambda.

- `arest.js`: the vocabulary and the strict mu. Lambda is read as what it is in JS: `LAMBDA` before the file's one
  parenthesized literal makes it a call, and `DEF`, `A`, `N`, `K`, `PHI` and `S1`..`S9` are bound to this host's
  functions. Each constructor is held to its name, so `S3` with four elements is refused, as the Java reader refuses
  it. A number is a 64-bit integer (a BigInt held to 64 bits, as Java's Long is).
- `registrations.js`: one body per registered Function lambda applies: the clock, `round`, the files,
  `module:root`, the crypt rows, `hook:seal`, and the SQLite engine (bun's `bun:sqlite`).
- `program.js`: the command line. It prints what lambda's `main` answers over the cells and the arguments, and exits
  by its verdict.

      bun program.js <address...>        # as java Program <address...>

- `serve.js`: one app's store over MCP on stdio. It builds the JSON-RPC envelopes around lambda's answers
  (`mcp:instructions`, `mcp:tools_json`, `k:as`, `k:mcp_call`, `mcp:prompts`, `mcp:prompt`, `mcp:prompt_description`,
  `mcp:skills`, `mcp:skill_read`, `mcp:not_committed`) and writes nothing of its own. Over the same store its answers
  are Java's, byte for byte. The verbalization patterns are served twice: as prompts, which a client offers a person as
  commands, and as the skill `skill://readings/SKILL.md`, which a client shows the model, whose description says to
  load it before a reading is written, changed or reviewed.

      bun serve.js <app .check directory>                        # as java Serve <dir>
      bun serve.js <app .check directory> --call <tool> <json>   # one call, answered on stdout

- `router.js`: every app over one MCP connection, as `java Router`. Its own store is the registry (`registry/`), whose
  App table names the apps; each app is a `serve.js` process, started at its first call and stopped after ten minutes
  without one. Every sentence it answers is lambda's (`router:*`); it starts, stops and speaks to the app servers.

      bun router.js                                              # as java Router

`AREST_REGISTRY` names the registry package and `AREST_LOGIN` the caller of every MCP call, whatever a call names. A credential login (`AREST_LOGIN_URL`) is the Java host's; this one does not start with one. Over HTTP the caller is still the `x-arest-caller` header, trusted from this machine only, until the generated interface signs a person in.

`AREST_LAMBDA`, `AREST_TESTS`, `AREST_SCENARIOS` and `AREST_CARRIERS` name the files, as for the Java host.

The `registry/` directory is the router's own readings and store.
