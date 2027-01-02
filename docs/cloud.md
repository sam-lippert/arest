# An app on the internet

Every host listens on loopback only. To let someone elsewhere use an app, put
its store on a server or in a Worker. Either way the app's readings decide who
may do what, so write those first.

## 1. Say who may do what

An app that authorizes no one in particular lets anyone write. Name the Users
and what each may do in the readings:

```
User 'reviewer' is authenticated.
User 'reviewer' is authorized for Permission 'list' on Function 'Decision'.
User 'reviewer' is authorized for Permission 'read' on Function 'Decision'.
```

The permissions are `list`, `read`, `create`, `update` and `delete`. Once a User
is declared, whatever isn't granted is refused.

A permission on an entity type covers all its columns. A column that has a grant of
its own needs that one: with
`User 'payroll' is authorized for Permission 'read' on Function 'EmployeeHasSalary'.`
only that User reads salaries, whoever else may read employees. A fact type with a
table of its own is granted by its name.

## 2. Compile the app

`java Compile <package directory> <store directory>` writes the store and its
program (see the [Java runner](../tools/java-runner/README.md)). Do this on your
own machine. The server only runs the result, and needs neither Java nor Lean.

## 3. Serve it

**On a server.** Copy the store directory, `lambda/base`, `lambda/sqlite` and a host to it. The
[JavaScript host](../tools/js-runner/README.md) needs Node from 22.16, or Bun,
and the [Rust host](../tools/rust-host/README.md) is one program. Run it as a user of its
own, and put a tunnel or a reverse proxy with TLS in front of its port. Allow for
the memory the app takes: a small one, with a program of 20 MB, takes about 130 MB
in Node for a write and 200 MB in Rust.

**In a Cloudflare Worker.** The [Worker](../tools/workers-host/README.md) keeps the
store in a Durable Object. Its README has the steps and the limits: 128 MB of
memory and 100 columns a table. Check your plan's limit on CPU time as well. A
write takes seconds, and the free plan's Workers have 10 milliseconds a request.

## 4. Let an MCP client in

An AI agent calls the app's tools over `POST /mcp`:

- on a server, `node host.js <store directory> --mcp <port>`, with the token in
  `AREST_MCP_TOKEN` and the client's User in `AREST_LOGIN`;
- in a Worker, `https://<worker>/mcp`, with the secret `MCP_TOKEN` and the variable
  `MCP_LOGIN`.

The client sends `Authorization: Bearer <token>`. Make the token long and random,
for example with `openssl rand -hex 32`, and keep it out of the readings and the
repository. Whoever holds it is that User, so give the client a User of its own
with only the grants it needs.

The client gets `resource`, `navigate`, `panes`, `actions` and `submit`, which
judge each call by the grants. The verbs that write or read the store directly,
such as `assert` and `query`, take their caller for the store's own. They are for
a client on the same machine, over stdio, and are not served here.
