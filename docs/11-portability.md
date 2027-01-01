# Hosts

A host is a program that serves a compiled app. It loads the definitions in `lambda/base` and the app's `app.lam`, and applies them to the store and to what the caller asks. It holds no rules of its own. So any host can serve any app, and they give the same answers.

## Which one

| Host | MCP on stdio | MCP over HTTP | HTTP | Event streams | Notes |
| --- | --- | --- | --- | --- | --- |
| [Java](../tools/java-runner/README.md) | yes | no | yes | yes | Compiles apps. `Router` serves all of yours over one connection. |
| [JavaScript](../tools/js-runner/README.md) | yes | yes | yes | yes | Bun, or Node from 22.16. |
| [Rust](../tools/rust-host/README.md) | yes | no | yes | no | One program. Answers one HTTP request at a time. |
| [C#](../tools/cs-runner/README.md) | yes | no | yes | no | Answers one HTTP request at a time. |
| [Python](../tools/py-runner/README.md) | yes | no | no | no | The shortest host, from Python 3.12. |
| [Cloudflare Worker](../tools/workers-host/README.md) | no | yes | yes | yes | The JavaScript host over a Durable Object's database. |
| [UEFI image](../engine/os/README.md) | no | no | yes | no | The Rust host without an operating system. Makes no calls outside. |

The evaluator in Rust also builds to WebAssembly. The JavaScript host can [run it](../tools/rust-host/README.md#webassembly) in place of its own.

Every HTTP listener is on loopback. [An app on the internet](cloud.md) says how to open one to others.

Only the compile needs Lean and Java. The machine that serves an app needs neither, unless it runs the Java host.

## Screens

The browser gets a viewer from the host. The [Swing](../tools/java-runner/README.md#gui--the-swing-platform) and [WPF](../tools/wpf-runner/README.md) clients and the [React adapter](../tools/react-runner/README.md) draw the same app with their own controls. Each registers the controls it has and draws the frame that the host answers.

## What a host provides

- **An evaluator:** Backus's primitives and combining forms, strict, with whole numbers of 64 bits.
- **The registered functions:** what no definition can compute, such as the clock, the database, the network, encryption and files. [metamodel/resolution.md](../metamodel/resolution.md) declares each, with what it takes and answers.
- **A way in:** MCP, HTTP or a screen.

Anything else belongs in the definitions. A rule or a shortcut in one host would have to be repeated in all of them.

A new host is right when it passes [hosts.py](../tools/lean-host/tests/hosts.py). The test puts the same calls to every host, each over its own copy of one store, and compares the answers and the databases with Java's.

Next: [An app on the internet](cloud.md)
