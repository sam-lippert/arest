# rust-host

The evaluator as a Rust library, and two hosts of it that serve a store the
core built (`java Compile`, see the [Java runner](../java-runner/README.md)).
Both give the answers the Java `Host` gives, which
[hosts.py](../lean-host/tests/hosts.py) checks.

## Native

```sh
cargo build --release --bin arest-serve
target/release/arest-serve <store directory>                        # MCP on stdio
target/release/arest-serve <store directory> --call <tool> <json>   # one call, answered on stdout
target/release/arest-serve <store directory> --http <port>          # the generated HTTP on loopback
```

`src/serve.rs` loads `lambda/base`, the driver of the store (`lambda/sqlite`,
or the one that `AREST_DRIVER` names) and the store's `app.lam`, and applies their
definitions. `src/wire.rs` reads JSON as the core's objects and writes them
back. `src/platform.rs` holds the registrations. `src/http.rs` answers the
generated HTTP, one request at a time and without event streams, which the
Java and JavaScript hosts have. The [UEFI image](../../engine/os/README.md)
serves the same HTTP.

## WebAssembly

```sh
cargo rustc --release --lib --target wasm32-unknown-unknown --crate-type cdylib --no-default-features
bun host.js <store directory> [--call <tool> <json> | --http <port>]
```

`host.js` is the [JavaScript host](../js-runner/README.md) with this evaluator
in place of its own. The module reads and applies the definitions. Each
registration, the database among them, is applied on the JavaScript side.
`AREST_WASM` names the module where it is not in cargo's target directory.
