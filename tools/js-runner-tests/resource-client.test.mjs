// node --test tools/js-runner-tests/resource-client.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { createResourceClient, fieldControl, fieldIssue, fieldReturn, linkPage, listEntries, dateText, entityFields, shownValue } from "../java-runner/resource-client.mjs";

const tick = () => new Promise(resolve => setImmediate(resolve));
const reply = (doc, status = 200) => Response.json(doc, { status });
const collection = ["Records"];
const path = ["Records", "a+b/c"];
const target = "/my%20app/Records/a%2Bb%2Fc";
const command = (where, operation, fields = [], confirmation = "") => Object.entries({
  title: operation, operation, confirmation, fields,
  submit: ["submit", where, operation, fields.map(([key, , initial]) => [key, initial])]
});
const create = command(collection, "create", [["id", "Record", "", "T"], ["note", "Note", "", "F"]]);
const remove = command(path, "delete", [], "Delete this entry?");
const item = (name = "Old") => ({
  kind: "item", path, commands: [command(path, "update", [
    ["2", "Name", name, "T"], ["1", "Name", "", "F"]
  ]), remove]
});
const list = { kind: "collection", path: collection, links: [["Record", path]], commands: [create] };

function fixture(doc = item()) {
  const streams = [], calls = [];
  class Source extends EventTarget {
    constructor(url) { super(); this.url = url; streams.push(this); }
    close() { this.closed = true; }
    emit(name) { this.dispatchEvent(new Event(name)); }
  }
  const apparent = { get: () => reply(doc), post: () => reply({ ...doc, outcome: "committed" }) };
  const client = createResourceClient({
    base: "/my%20app/", EventSource: Source, fetch: async (url, options) => {
      assert.equal(options.mode, "same-origin");
      assert.equal(options.redirect, "error");
      assert.equal(options.cache, "no-store");
      calls.push([url, options.body && JSON.parse(options.body)]);
      return options.method === "POST" ? apparent.post() : apparent.get(url);
    }
  });
  return { client, state: client.getSnapshot, apparent, calls, streams };
}

test("Follow the server's role order, submit address, confirmation and resulting resource for CRUDL", async () => {
  const { client, state, apparent, calls, streams } = fixture(list);
  await client.open(collection);
  assert.equal(state().resource.links[0][1][1], "a+b/c");
  const add = state().forms[0];
  assert.equal(add.fields[1].required, false);
  client.submit(add.key);
  assert.equal(calls.length, 1);
  client.edit(add.key, "id", path[1]);
  apparent.post = () => reply({ ...item(), outcome: "committed" });
  await client.submit(add.key);
  assert.deepEqual(calls.at(-1), ["/my%20app/submit",
    [collection, "create", [["id", ""], ["note", ""]], [["id", path[1]], ["note", ""]]]]);
  assert.equal(streams[0].closed, true);
  assert.equal(streams[1].url, "/my%20app/events/Records/a%2Bb%2Fc");
  const [update, del] = state().forms;
  assert.equal(update.fields[0].label, "Name (role 2)");
  client.edit(update.key, "2", "New");
  apparent.post = () => reply({ ...item("New"), outcome: "committed" });
  await client.submit(update.key);
  assert.deepEqual(calls.at(-1), ["/my%20app/submit",
    [path, "update", [["2", "Old"], ["1", ""]], [["2", "New"], ["1", ""]]]]);
  await client.submit(del.key, () => false);
  assert.equal(calls.length, 3);
  apparent.post = () => reply({ ...list, outcome: "committed" });
  await client.submit(del.key, message => message === "Delete this entry?");
  assert.deepEqual(calls.at(-1), ["/my%20app/submit", [path, "delete", [], []]]);
  assert.deepEqual(state().path, collection);
  assert.ok(state().feedback && !state().feedback.problem);
  client.close();
  assert.ok(streams.every(s => s.closed));
});

test("Refresh only the open resource on ready and invalidate, preserve drafts, detect changes, drop revoked offers", async () => {
  const { client, state, apparent, calls, streams } = fixture();
  await client.open(path);
  const stream = streams[0];
  const { key } = state().forms[0];
  client.edit(key, "2", "Editing");
  stream.emit("ready");
  await tick();
  assert.equal(state().live, "live");
  assert.equal(state().forms[0].fields[0].value, "Editing");
  assert.equal(state().forms[0].review, false);
  stream.onerror();
  assert.equal(state().live, "reconnecting");
  apparent.get = () => reply(item("Other edit"));
  stream.emit("ready");
  await tick();
  const [form] = state().forms;
  assert.equal(form.review, true);
  assert.equal(form.fields[0].value, "Editing");
  assert.equal(form.fields[0].initial, "Other edit");
  await client.submit(key);
  assert.equal(calls.length, 3);
  client.review(key, true);
  assert.equal(state().forms[0].fields[0].value, "Other edit");
  client.edit(key, "2", "New draft");
  apparent.get = () => reply({ kind: "item", path });
  stream.emit("invalidate");
  await tick();
  assert.deepEqual(state().forms, []);
  await client.submit(key);
  assert.equal(calls.length, 4);
  apparent.get = () => reply(item());
  stream.emit("invalidate");
  await tick();
  assert.equal(state().forms[0].fields[0].value, "Old");
  apparent.get = () => reply({}, 403);
  stream.emit("invalidate");
  await tick();
  assert.deepEqual(state().forms, []);
  assert.equal(state().resource.kind, "error");
  assert.ok(calls.every(([url]) => url === target));
});

test("Read-only forecasts never yield submits. Executable triggers bind only the advertised roles", async () => {
  const actions = [Object.entries({ transition: "Forecast" }), Object.entries({
    transition: "Advance", submit: ["submit", ...path, "Advance"], fields: [["3", "Remark"]]
  })];
  const { client, state, calls } = fixture({ kind: "item", path, actions });
  await client.open(path);
  assert.equal(state().forms.length, 1);
  const form = state().forms[0];
  client.edit(form.key, "3", "ok");
  await client.submit(form.key);
  assert.deepEqual(calls.at(-1), ["/my%20app/submit", [...path, "Advance", [["3", "ok"]]]]);
});

test("Where a person can sign in, the page offers nothing until they have, and then shows who acts", async () => {
  const approve = ["submit", path, "approve"];
  let person = { signIn: true, provider: "id.example", user: "", name: "" };
  const doc = { kind: "item", path, state: "Asked", commands: [remove], actions: [Object.entries({ transition: "approve",
    to: "Approved", submit: [...approve, []], fields: [["1", "User", "", "T"], ["2", "Reason", "", "F"]] })] };
  const sent = [];
  const client = createResourceClient({ base: "/my%20app/", EventSource: undefined, session: "/session",
    async fetch(url, options) {
      if (url !== "/session") {
        const mine = structuredClone(doc);
        Object.fromEntries(mine.actions[0]).fields[0][2] = person.user || "server";
        return reply(mine);
      }
      if (options.method !== "POST") return reply(person);
      const { key } = JSON.parse(options.body);
      sent.push(key);
      if (key === "wrong") return reply({}, 401);
      person = { ...person, user: key && "u-7", name: key && "Ann" };
      return reply(person);
    } });
  await client.open(path);
  assert.deepEqual([client.getSnapshot().person.provider, client.getSnapshot().forms], ["id.example", []]);
  assert.equal(await client.sign("wrong"), 401);
  assert.deepEqual([client.getSnapshot().person.user, client.getSnapshot().forms], ["", []]);
  assert.equal(await client.sign("k-7"), 0);
  await tick();
  const form = client.getSnapshot().forms.find(f => !f.command);
  assert.deepEqual(form.fields.map(f => [f.value, !!f.own]), [["u-7", true], ["", false]]);
  assert.equal(fieldControl(form.fields[0]).props.readOnly, true);
  assert.equal(client.getSnapshot().forms.length, 2);
  // The session ended elsewhere: the next read says so, and the page offers nothing again.
  person = { ...person, user: "", name: "" };
  await client.refresh();
  assert.deepEqual(client.getSnapshot().forms, []);
  await client.sign("");
  assert.deepEqual(sent, ["wrong", "k-7", ""]);
  client.close();
});

test("A person the host knows is signed in where their own browser opens the page, and no key is sent", async () => {
  let person = { signIn: true, provider: "id.example", user: "", name: "", open: true }, reads = 0, share = true, status = 200;
  const sent = [];
  const client = createResourceClient({ base: "/my%20app/", EventSource: undefined, session: "/session",
    async fetch(url, options) {
      if (url !== "/session") return reply(item());
      if (options.method === "POST") { sent.push(JSON.parse(options.body)); return reply({ opened: true }, status); }
      if (sent.length && share && ++reads === 2) person = { ...person, user: "u-7", name: "Ann", open: false };
      return reply(person);
    } });
  await client.open(path);
  assert.equal(client.getSnapshot().person.open, true);
  status = 404;
  assert.equal(await client.arrive("/my%20app/x", 3, 0), "refused");
  status = 200; share = false;
  assert.equal(await client.arrive("/my%20app/x", 3, 0), "opened");
  assert.equal(client.getSnapshot().person.user, "");
  share = true;
  assert.equal(await client.arrive("/my%20app/x", 3, 0), "signed in");
  assert.equal(client.getSnapshot().person.name, "Ann");
  assert.deepEqual(sent, Array(3).fill({ open: "/my%20app/x" }));
  client.close();
});

test("Invalidations during a write collapse into one read. Ignore events from a previous address", async () => {
  const { client, state, calls, streams, apparent } = fixture();
  await client.open(path);
  const pending = Promise.withResolvers();
  apparent.post = () => pending.promise;
  const key = state().forms[0].key;
  const saving = client.submit(key);
  await client.submit(key);
  streams[0].emit("invalidate");
  streams[0].emit("invalidate");
  assert.equal(calls.length, 2);
  pending.resolve(reply({ ...item(), outcome: "committed" }));
  await saving;
  await tick();
  assert.equal(calls.length, 3);
  assert.ok(state().feedback && !state().feedback.problem);
  apparent.get = () => reply(list);
  await client.open(collection);
  streams[0].emit("invalidate");
  await tick();
  assert.equal(calls.length, 4);
  assert.deepEqual(state().path, collection);
});

test("Conflict preserves a draft for review. Validation is recoverable. Never retry an unconfirmed write", async () => {
  const { client, state, apparent, calls } = fixture();
  await client.open(path);
  const { key } = state().forms[0];
  client.edit(key, "2", "Mine");
  apparent.post = () => reply({ ...item("Theirs"), outcome: "conflict" }, 409);
  await client.submit(key);
  assert.equal(state().forms[0].review, true);
  client.review(key);
  apparent.post = () => reply({ ...item("Theirs"), details: [["Unique"]] }, 422);
  await client.submit(key);
  assert.deepEqual(state().feedback.details, ["Unique"]);
  assert.equal(state().forms[0].fields[0].value, "Mine");
  assert.equal(calls.at(-1)[1][2][0][1], "Theirs");
  apparent.post = () => { throw Error("Network failure"); };
  await client.submit(key);
  assert.equal(state().feedback.reload, true);
  await client.submit(key);
  assert.equal(calls.length, 4);
});

test("Changing addresses while saving waits for the answer without accepting a stale response", async () => {
  const { client, state, apparent, calls } = fixture();
  await client.open(path);
  const pending = Promise.withResolvers();
  apparent.post = () => pending.promise;
  client.submit(state().forms[0].key);
  apparent.get = () => reply({ kind: "root", path: [] });
  client.open(collection);
  const root = client.open([]);
  await tick();
  assert.equal(calls.length, 2);
  pending.resolve(reply({ ...item(), outcome: "committed" }));
  await root;
  assert.equal(calls.length, 3);
  assert.equal(state().resource.kind, "root");
  assert.equal(state().feedback, null);
});

test("Reject path escapes and fall back to manual reads when streams are unavailable", async () => {
  assert.throws(() => createResourceClient({ base: "//example.org/" }));
  assert.throws(() => createResourceClient({ base: "/x/%2e%2e/" }));
  const client = createResourceClient({ fetch: async () => reply(list), EventSource: null });
  assert.equal(client.address(["x", ".."]), null);
  assert.equal(client.address(["x", ""]), null);
  await client.open(collection);
  assert.equal(client.getSnapshot().live, "off");
  assert.equal(client.getSnapshot().forms.length, 1);
});

test("Ordered labels are searched and paged locally without reconstructing a withheld path", () => {
  const rows = [["Row 10", []], ["Row 2", ["Records", "two"]], ["Other", []], ["Row 3", []]];
  const first = linkPage(rows, { query: "row", size: 2, order: "asc" });
  assert.deepEqual(first.rows, [rows[1], rows[3]]);
  assert.equal(first.pages, 2);
  const last = linkPage(rows, { query: "Row", size: 2, order: "asc", page: 4 });
  assert.equal(last.page, 1);
  assert.deepEqual(last.rows, [["Row 10", []]]);
  assert.equal(linkPage(rows).rows[0][0], "Row 10");
  assert.deepEqual(linkPage(rows, { query: "unknown" }).rows, []);
});

test("An entry shows what its item says, and is found and ordered by it", () => {
  const doc = { links: [["n1", ["Note", "n1"]], ["n2", ["Note", "n2"]], ["n3", ["Note", "n3"]]], items: [
    ["n1", [["Text", "Pump"], ["Subtext", "ada \u2192 ben"], ["DateText", "2026-03-02T09:30:00Z"]]],
    ["n3", [["Text", "Fan"], ["DateText", "2026-04-01"], ["MessageText", "It hums."]]]] };
  const rows = listEntries(doc);
  assert.deepEqual(rows[1], ["n2", ["Note", "n2"]]);
  assert.equal(rows[0][2].Subtext, "ada \u2192 ben");
  const names = options => linkPage(rows, options).rows.map(([name]) => name);
  assert.deepEqual(names({ query: "HUMS" }), ["n3"]);
  assert.deepEqual(names({ order: "new" }), ["n3", "n1", "n2"]);
  assert.deepEqual(names({ order: "old" }), ["n1", "n3", "n2"]);
  assert.deepEqual(names({ order: "asc" }), ["n3", "n2", "n1"]);
  assert.deepEqual(listEntries({ links: [["n1", []]] }), [["n1", []]]);
  assert.equal(dateText("soon"), "soon");
  assert.equal(dateText("2026-02-01"), new Intl.DateTimeFormat(undefined, { dateStyle: "medium" }).format(new Date(2026, 1, 1)));
  assert.match(dateText("2026-03-02T09:30:00Z"), /2026/);
});

test("Order-independent keyed descriptors validate choices and preserve signed or padded lexical values", async () => {
  const update = command(path, "update", [["code", "Code", "007", "T"], ["choice", "Choice", "", "F"]]);
  update.push(["design", [
    ["choice", Object.entries({ Control: "selectlist", Items: ["Left", "Right"] })],
    ["code", Object.entries({ Control: "textbox", KeyboardType: "number", TextCompletion: "disabled",
      Placeholder: "Enter a code", KeyboardReturnType: "go" })]
  ]]);
  const { client, state, calls } = fixture({ kind: "item", path, commands: [update] });
  await client.open(path);
  const { fields, key } = state().forms[0];
  const { props } = fieldControl(fields[0]);
  assert.equal(props.value, "007");
  assert.equal(props.inputMode, "numeric");
  assert.equal(props.enterKeyHint, "go");
  assert.equal(props.autoComplete, "off");
  assert.equal(props.autoCapitalize, "off");
  assert.equal(props.placeholder, "Enter a code");
  assert.equal(fieldControl(fields[1]).tag, "select");
  assert.equal(fieldIssue(fields[1]), "");
  client.edit(key, "choice", "Unavailable");
  assert.equal(client.hasDraft(), true);
  await client.submit(key);
  assert.equal(calls.length, 1);
  client.edit(key, "choice", "Right");
  await client.submit(key);
  assert.deepEqual(calls[1][1].at(-1), [["code", "007"], ["choice", "Right"]]);
  assert.equal(client.hasDraft(), false);
});

test("Keyboard navigation stays inside the current form. Newlines and composition remain editable", () => {
  let focused = 0, prevented = 0;
  const target = { tagName: "INPUT", form: { elements: [{ name: "other", focus: () => focused++ }] } };
  const next = { KeyboardReturnType: "next", NextField: "other" };
  const enter = { key: "Enter", target, preventDefault: () => prevented++ };
  fieldReturn(enter, next);
  fieldReturn({ ...enter, isComposing: true }, next);
  fieldReturn({ ...enter, target: { tagName: "TEXTAREA" } }, next);
  assert.equal(focused, 1);
  assert.equal(prevented, 1);
});

const directory = {
  kind: "collection", path: collection,
  links: [["List only", []], ...["A", "B", "C", "D", "E", "F", "G", "H"].map(v => [v, [...collection, v]])]
};

function deleteOffer(id, witness = "one", design = []) {
  const key = [...collection, id];
  return { kind: "item", path: key, commands: [Object.entries({
    operation: "delete", title: "Delete", confirmation: "Delete this entry?", fields: [], design,
    submit: ["submit", key, "delete", [["Name", witness]]]
  })] };
}

test("Selection has no implicit authority. Review rechecks witnesses and independent outcomes without retries", async () => {
  const { client, state, apparent, calls } = fixture(directory);
  await client.open(collection);
  for (const [, key] of directory.links) client.selectEntry(key);
  client.selectEntry([...collection, "Unlisted"]);
  assert.equal(state().selected.length, 8);
  let changed = false;
  apparent.get = url => {
    const id = url.split("/").at(-1);
    if (id === "Records") return reply(directory);
    if (id === "H") return reply({ kind: "item", path: [...collection, id] });
    if (changed && id === "B") return reply(deleteOffer(id, "changed"));
    if (changed && id === "C") return reply({}, 403);
    if (changed && id === "G") return reply(deleteOffer(id, "one", [["unexpected", []]]));
    return reply(deleteOffer(id));
  };
  await client.reviewDeletes();
  assert.equal(state().deletion.count, 7);
  assert.equal(calls.filter(([, body]) => body).length, 0);
  await client.deleteReviewed(() => false);
  assert.equal(calls.filter(([, body]) => body).length, 0);
  let confirmations = 0;
  changed = true;
  apparent.post = () => {
    const id = calls.at(-1)[1][0][1];
    if (id === "D") return reply({}, 409);
    if (id === "E") return reply({}, 422);
    if (id === "F") throw Error("Lost response");
    return reply({ ...directory, outcome: "committed" });
  };
  await client.deleteReviewed(prompt => {
    confirmations++;
    return prompt.includes("7 reviewed entries") && prompt.includes("separate write");
  });
  assert.equal(confirmations, 1);
  const writes = calls.filter(([, body]) => body);
  assert.deepEqual(writes.map(([, body]) => body[0][1]), ["A", "D", "E", "F"]);
  assert.deepEqual(writes[0][1], [["Records", "A"], "delete", [["Name", "one"]], []]);
  assert.deepEqual(state().deletion.rows.map(row => row.message), [
    "Deleted", "Offer changed. Skipped.", "Access denied", "Offer changed. Skipped.",
    "Refused by the server", "Result unknown. Check before trying again.", "No eligible delete action",
    "Excluded from review"
  ]);
  assert.equal(state().selected.length, 0);
  await client.deleteReviewed(() => true);
  assert.equal(calls.filter(([, body]) => body).length, 4);
});

test("A late invalidation between deletes rechecks the listing and offer once before writing", async () => {
  for (const scenario of ["stable", "invalidated again", "changed witness", "unlisted"]) {
    const { client, state, apparent, calls, streams } = fixture(directory);
    await client.open(collection);
    for (const id of ["A", "B"]) client.selectEntry([...collection, id]);
    let checks = 0;
    const writes = [];
    apparent.post = () => {
      writes.push(calls.at(-1)[1][0][1]);
      return reply({ ...directory, outcome: "committed" });
    };
    apparent.get = url => {
      const id = url.split("/").at(-1);
      if (id === "Records") return reply(scenario === "unlisted" && checks ? { ...directory, links: [] } : directory);
      if (id === "B" && writes.length === 1) {
        // A's commit notification arrives during B's pre-submit request.
        checks++;
        if (checks === 1 || scenario === "invalidated again") streams[0].emit("invalidate");
        if (checks === 2 && scenario === "changed witness") return reply(deleteOffer(id, "new"));
      }
      return reply(deleteOffer(id));
    };
    await client.reviewDeletes();
    await client.deleteReviewed(() => true);
    assert.equal(checks, scenario === "unlisted" ? 1 : 2, scenario);
    assert.deepEqual(writes, scenario === "stable" ? ["A", "B"] : ["A"], scenario);
    const messages = state().deletion.rows.map(r => r.message);
    const second = scenario === "stable" ? "Deleted" : scenario === "unlisted" ? "Skipped" : "Offer changed. Skipped.";
    assert.deepEqual(messages, ["Deleted", second], scenario);
  }
});

test("Invalidation and list revocation discard the review", async () => {
  const { client, state, apparent, calls, streams } = fixture(directory);
  await client.open(collection);
  const key = ["Records", "A"];
  client.selectEntry(key);
  apparent.get = url => reply(url.endsWith("/A") ? deleteOffer("A") : directory);
  await client.reviewDeletes();
  assert.equal(state().deletion.count, 1);
  streams[0].emit("invalidate");
  await tick();
  assert.equal(state().deletion.phase, "expired");
  await client.deleteReviewed(() => true);
  await client.reviewDeletes();
  apparent.get = () => reply({}, 403);
  await client.deleteReviewed(() => true);
  assert.equal(state().resource.kind, "error");
  assert.deepEqual(state().selected, []);
  assert.equal(state().deletion, null);
  assert.equal(calls.filter(([, body]) => body).length, 0);
});

test("A changed location stops the remaining requests and ignores the previous selection’s response", async () => {
  const { client, state, apparent, calls } = fixture(directory);
  await client.open(collection);
  client.selectEntry(["Records", "A"]);
  client.selectEntry(["Records", "B"]);
  apparent.get = url => reply(url.endsWith("/Records") ? directory : deleteOffer(url.at(-1)));
  await client.reviewDeletes();
  const pending = Promise.withResolvers();
  apparent.post = () => pending.promise;
  const commit = client.deleteReviewed(() => true);
  await tick();
  apparent.get = () => reply({ kind: "root", path: [] });
  const navigate = client.open([]);
  pending.resolve(reply({ ...directory, outcome: "committed" }));
  await Promise.all([commit, navigate]);
  assert.equal(calls.filter(([, body]) => body).length, 1);
  assert.equal(state().resource.kind, "root");
  assert.deepEqual(state().selected, []);
  assert.equal(state().deletion, null);
});

test("An entity's fields hold the lists that their links lead to, and the fields of its other pages", async () => {
  const field = (name, said) => [name, Object.entries({ Text: name, ...said })];
  const note = { kind: "collection", path: ["Note.2", path[1]], links: [["n1", ["Note", "n1"]]],
    items: [["n1", [["Text", "Called back"]]]] };
  const other = { kind: "item", path: ["Files", path[1]],
    fields: [field("Size", { Value: "12" }), field("Name", { Value: "Old" }), field("Records", { List: path }), field("Tag", { List: ["Tag.1", path[1]] })] };
  const pages = { "/my%20app/Note.2/a%2Bb%2Fc": note, "/my%20app/Files/a%2Bb%2Fc": other };
  const page = { ...item(), fields: [field("Name", { Value: "Old" }), field("Paid", { Value: "T", Control: "switch" }),
    field("Note", { List: note.path }), field("Files", { List: other.path }), field("Gone", { List: ["Gone.1", path[1]] })] };
  const { client, state, apparent, calls, streams } = fixture(page);
  apparent.get = url => url === target ? reply(page) : pages[url] ? reply(pages[url]) : reply({}, 403);
  await client.open(path);
  for (let i = 0; i < 10; i++) await tick();
  assert.deepEqual(calls.map(([url]) => url).sort(), [target, ...Object.keys(pages), "/my%20app/Gone.1/a%2Bb%2Fc", "/my%20app/Tag.1/a%2Bb%2Fc"].sort());
  const fields = entityFields(state().resource, state().lists);
  assert.deepEqual(fields.map(f => f.name), ["Name", "Paid", "Note", "Size", "Tag", "Gone"]);
  assert.deepEqual(listEntries(fields[2].page), [["n1", ["Note", "n1"], { Text: "Called back" }]]);
  assert.deepEqual(listEntries(fields[5].page), []);
  // A change in a list alone is seen too, and a page left behind takes its lists with it.
  pages["/my%20app/Note.2/a%2Bb%2Fc"] = { ...note, links: [] };
  streams[0].emit("invalidate");
  for (let i = 0; i < 10; i++) await tick();
  assert.deepEqual(listEntries(entityFields(state().resource, state().lists)[2].page), []);
  apparent.get = () => reply(list);
  await client.open(collection);
  assert.equal(state().lists.size, 0);
  client.close();
});

test("A value is said as its type is read", () => {
  const said = (Value, more = {}) => shownValue({ Value, ...more });
  assert.deepEqual(said("T", { Control: "switch" }), { text: "Yes" });
  assert.deepEqual(said("secret", { Control: "passwordbox" }), { text: "••••••••" });
  assert.equal(said("2026-06-12", { Control: "datepicker" }).moment, "2026-06-12");
  assert.equal(said("ada@example.com", { JSONFormat: "email" }).href, "mailto:ada@example.com");
  assert.equal(said("https://example.com/a", { Format: "uri" }).href, "https://example.com/a");
  assert.equal(said("https://example.com/a").href, "https://example.com/a");
  assert.equal(said("https://example.com/a", { Format: "plain" }).href, undefined);
  assert.equal(said("javascript:alert(1)", { Format: "uri" }).href, undefined);
  assert.equal(said("+1 (555) 010-0100", { Format: "phone" }).href, "tel:+15550100100");
  assert.deepEqual(said("c1", { Called: "Ada Park" }), { text: "Ada Park", long: false });
  assert.equal(said("one\ntwo").long, true);
});
