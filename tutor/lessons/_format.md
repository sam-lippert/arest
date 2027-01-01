# How a lesson is written

A lesson is one Markdown file, `NN-title.md`, that a person can read and a test can run. [tests/lessons.py](../../tools/lean-host/tests/lessons.py) takes the lessons of the three tracks in their order, as one learner would: it starts with an empty app and does what each says.

```markdown
# Lesson <track><number>: <title>

**Goal:** <what the learner can do afterwards, in one sentence>
**Before:** <the lessons that come first, or nothing>

<two or three short paragraphs: what is about to happen, and why>

## Do it

<blocks to run, with a sentence before each that needs one>

## Check

<one block with what the app must answer now>

**Next:** <a link to the next lesson>
```

## Blocks

A block opens with `~~~` and a word, and closes with `~~~`.

| Word | What stands in the block |
| --- | --- |
| `readings` | Sentences that are added to the readings of the app, which is then compiled. |
| the name of a [verb](../../docs/09-mcp-verbs.md) | The verb's `args`, as an MCP client sends them. |
| `expect` | Questions, each followed by its answer: a line that opens with `=` for each row. They are written as in the [dialogues](../../tools/lean-host/tests/dialogues.py) of the examples. |

With `refused` after the word, as in `~~~ assert refused`, the app must refuse what the block says.

## Rules

- A lesson builds on those before it, in one app. It names them under **Before**.
- It shows one idea. A second idea is a second lesson.
- Every lesson has a check, and the check fails without what the lesson does.
