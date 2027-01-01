# The tutor

The tutor teaches AREST in two ways. The [lessons](lessons/) build one small app from nothing, a sentence at a time. The [readings](readings/) are larger apps, each about something you know, that show what the lessons teach at work.

## The lessons

Start with [E1: Describe your app](lessons/easy/01-describe.md). Three tracks of four, six and eight lessons lead from saying what you want, over making the calls yourself, to writing the sentences. Each ends in a check: questions, and what the app must answer.

The `tutor` [verb](../docs/09-mcp-verbs.md) is a help beside them. Every app has it. It answers one FORML 2 pattern with an example, or the list of them.

## The larger apps

They are one package, so an order can be for a product of the catalog. Compile it into a store of its own, and ask it questions:

```bash
java -Xss512m -cp "tools/java-runner;tools/lib/sqlite-jdbc.jar;tools/lib/slf4j-api.jar" Compile tutor <store directory>
```

Or name it in the [registry](../tools/java-runner/README.md), and it is an app of the `arest` MCP server like any other.

| Readings | What they show |
| --- | --- |
| [catalog](readings/catalog.md) | Entity and value types, a subtype that is one of two, a fact as a thing (a product in a size and a color), a hierarchy without cycles, and obligations. |
| [orders](readings/orders.md) | Two state machines, a guard, a total that is added up, a discount that is calculated, a default, and a subset. |
| [tasks](readings/tasks.md) | A fact about three things, tasks that block tasks, counts and a percentage, and a rule that reads a status. |
| [content](readings/content.md) | Articles that are related both ways, a publishing cycle that can go back, and an obligation about a status. |
| [scheduling](readings/scheduling.md) | Rooms that are never taken twice at a time, a booking that is a fact about a meeting and a room, and seniority that carries on. |
| [notifications](readings/notifications.md) | At least one channel, a delivery that can fail and be tried again, and what is not known. |
| [authoring](readings/authoring.md) | The steps of designing a schema, as a machine that says which verbs help at each. |
| [_config](readings/_config.md) | An object type that lives at another service. |

Read them in this order if the way of modeling is new to you.

## Your own

Make a folder with a `package.json`, and write your sentences in its `readings/`. [Writing readings](../docs/02-writing-readings.md) and [Constraints](../docs/03-constraints.md) say how. The compile names every sentence that it can't read.

[tests/lessons.py](../tools/lean-host/tests/lessons.py) takes all the lessons and compiles the larger apps, so they work with the version they come with.
