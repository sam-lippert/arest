# cs-runner: the C# host

## Serve one app

`host/` serves a store the core built (`java Compile`, see the
[Java runner](../java-runner/README.md)) over MCP on stdio, with the answers
the Java `Host` gives. From this directory:

```sh
dotnet build host -c Release -o host/bin/host
dotnet host/bin/host/cs-host.dll <store directory>
dotnet host/bin/host/cs-host.dll <store directory> --call <tool> <json>
dotnet host/bin/host/cs-host.dll <store directory> --http <port>          # the generated HTTP on loopback
```

`Host.cs` loads `lambda/base`, the driver of the store (`lambda/sqlite`) and the
store's `app.lam`, and applies their definitions. `Wire.cs` reads JSON as the core's objects and writes them back.
`Http.cs` answers the generated HTTP, one request at a time and without event
streams, which the Java and JavaScript hosts have.
`AREST_LOGIN` names the caller, `AREST_BASE` another `lambda/base` and
`AREST_DRIVER` another driver.
[hosts.py](../lean-host/tests/hosts.py) holds it to Java's answers.

## The files

`Vocabulary.cs` registers the definitions `Reader.cs` reads, and a name given
twice is refused. `Mu.cs` evaluates them: atoms through the definitions and
then the primitives, numbers as selectors, and Backus's forms. It is strict.
A selector on an atom throws, and so does a comparison across kinds.
`Registrations.cs` holds one body for each function that
`metamodel/resolution.md` declares as registered. No semantics live here.
