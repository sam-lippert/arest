# workers-host

One app served by the core as a Cloudflare Worker. The
[JavaScript host](../js-runner/README.md) runs in a Durable Object, whose own
SQLite database is the store's. It answers the generated HTTP, with the
browser's viewer, the event streams and, for a client that holds its token,
MCP.

## Put a store in it

Compile the app first (`java Compile`, see the
[Java runner](../java-runner/README.md)). `dump.py` writes the store, the core
and the app's program as parts the Worker imports:

```sh
python -I dump.py <store directory> <out directory>
wrangler secret put IMPORT_TOKEN
wrangler deploy
curl -X POST -H "Authorization: Bearer $IMPORT_TOKEN" --data-binary @<out>/part-0001.json "https://<worker>/_arest/import?first=1"
curl -X POST -H "Authorization: Bearer $IMPORT_TOKEN" --data-binary @<out>/part-0002.json "https://<worker>/_arest/import"
```

Send every part, in order. The first replaces whatever store was there. To try
it on this machine, use `wrangler dev --var IMPORT_TOKEN:<any>`.

## Who is asking

A request is nobody's unless a service in front says whose it is. That service
sends `Authorization: Bearer <CALLER_TOKEN>`, the Worker's secret of that name,
and names the caller in `x-arest-caller`. Without the token the header is
ignored, and the request may do what the app lets anyone do. An app whose
readings authorize no one in particular lets anyone write, so put such an app
behind an access policy.

`python -B tools/lean-host/tests/worker.py` runs a Worker on this machine and
holds its answers to the Java host's.

## MCP

An MCP client connects to `https://<worker>/mcp` and sends
`Authorization: Bearer <MCP_TOKEN>`. Give the Worker that secret with
`wrangler secret put MCP_TOKEN`, and name the caller the client is in the
variable `MCP_LOGIN`. Without both, `/mcp` answers 401.

The tools are the verbs that judge a call by its caller's grants: `resource`,
`navigate`, `panes`, `actions` and `submit`. The verbs that write or read the
store directly are not listed, and a call of one is refused. So a client reads
what its caller may read, and writes only by following an offer made to that
caller. Give the client a User of its own, with the grants it needs in the
app's readings. Don't name a person's, or the client may do whatever that person may.

A message is one POST and its answer one JSON body. The endpoint keeps no
session and serves the protocol's revisions from 2024-11-05 to 2026-07-28.

## Calls outside

A Durable Object can't wait for a reply in the middle of a verb. So where a verb
sends a request, the host stops it, awaits the reply, and applies the verb
again. Whatever the verb had read or written answers what it answered before,
so no statement runs twice and nothing is sent twice. Each reply costs one more
run of the verb's own computing. Reads are answered during the wait, and the
next write waits its turn.

A connection's credential is sealed in the store. To open it, give the Worker
the key the app was compiled with: `wrangler secret put AREST_MASTER_KEY`.

## What the platform allows

- A table has at most 100 columns. `dump.py` names a table that has more and
  writes nothing. Give subtypes of that type a table of their own with
  `Fact Type '…IsASubtypeOf…' has Assimilation Absorption Choice 'Separate'.`
- A compound select has at most five terms, which the core keeps to, and a
  statement at most 100 KB.
- The Worker has 128 MB of memory. A definition is read from the database when
  it is first applied, so the program itself can be larger.
