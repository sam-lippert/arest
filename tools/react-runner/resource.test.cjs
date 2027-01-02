// Optional renderer checks with jsdom, react and react-dom on Node's module path.
const { test } = require("node:test");
const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const { resolve } = require("node:path");
const { JSDOM } = require("jsdom");

const tick = () => new Promise(resolve => setImmediate(resolve));
const path = ["Records", "one"];
const field = (name, said) => [name.toLowerCase(), Object.entries({ Text: name, ...said })];
const item = (value, more = []) => ({
  kind: "item", path, facts: [["Name", [["one", value]]]], fields: [field("Name", { Value: value }), ...more],
  readings: [[["forward", ["", "one", "has name", value, ""]], ["back", ["", value, "names", "one", ""]]]],
  commands: [Object.entries({ title: "Save changes", operation: "update", fields: [["name", "Name", value, "T"]],
    submit: ["submit", path, "update", [["name", value]]], confirmation: "" })]
});
function fixture() {
  const posts = [], streams = [];
  const state = { doc: item("Original") };
  class Source extends EventTarget {
    constructor(url) { super(); this.url = url; streams.push(this); }
    emit() { this.dispatchEvent(new Event("invalidate")); }
    close() { this.closed = true; }
  }
  async function fetch(url, options) {
    if (options.method === "POST") {
      posts.push([url, JSON.parse(options.body)]);
      return Response.json({ ...item("Draft"), outcome: "committed" });
    }
    if (url === "/") return Response.json({ kind: "root", path: [], links: [["Records", ["Records"]]] });
    return Response.json(state.doc);
  }
  return { fetch, Source, posts, streams, state };
}

test("Served viewer shows an entity's fields, and keeps the editor, selection and caret during a live refresh", async () => {
  const { fetch, Source, posts, streams, state } = fixture();
  const read = name => readFileSync(resolve(__dirname, "../java-runner", name), "utf8");
  const html = read("browser.html").replace("/* AREST_RESOURCE_CLIENT */", read("resource-client.mjs"));
  const { window } = new JSDOM(html, { url: "http://127.0.0.1/Records/one", runScripts: "outside-only" });
  Object.assign(window, { fetch, EventSource: Source, matchMedia: () => ({ matches: false }) });
  window.HTMLElement.prototype.scrollIntoView = () => {};
  const find = selector => window.document.querySelector(selector);
  window.eval(find("script[type=module]").textContent.replaceAll(/^export /gm, ""));
  await tick();
  assert.equal(find("#collections [aria-current]").textContent, "Records");
  assert.equal(streams[0].url, "/events/Records/one");
  const shown = () => [...window.document.querySelectorAll(".record")].map(r => r.textContent);
  assert.deepEqual(shown(), ["NameOriginal"]);
  find("[data-focus=edit]").click();
  // While the fields are edited, their controls stand in their place.
  assert.deepEqual(shown(), []);
  const input = find("form input");
  input.focus();
  input.value = "Draft";
  input.setSelectionRange(2, 4);
  input.dispatchEvent(new window.Event("input"));
  state.doc = { ...item("Original", [field("Paid", { Control: "switch", Value: "T" }), field("Owner", { Value: "c1", Called: "Ada", Path: ["People", "c1"] }),
    field("Due", { Control: "datepicker", Value: "2026-06-12" })]), state: "Changed", links: [["Listed only", []]] };
  streams[0].emit();
  await tick();
  assert.equal(find(".state").textContent, "Changed");
  assert.deepEqual(shown().slice(0, 2), ["PaidYes", "OwnerAda"]);
  assert.equal(find(".record a").getAttribute("href"), "/People/c1");
  assert.equal(find(".record time").dateTime, "2026-06-12");
  // An entity's page lists no facts and no fact types.
  assert.ok(!find(".statement") && !find(".entry"));
  const updated = find("form input");
  assert.equal(window.document.activeElement === updated, true);
  assert.equal(updated.value, "Draft");
  assert.deepEqual([updated.selectionStart, updated.selectionEnd], [2, 4]);
  find("form button[type=submit]").click();
  await tick();
  assert.deepEqual(posts, [["/submit", [path, "update", [["name", "Original"]], [["name", "Draft"]]]]]);
  assert.match(find(".feedback").textContent, /Saved/);
  // What was saved is read as the entity's fields again.
  assert.ok(!find("form.transition"));
  assert.deepEqual(shown(), ["NameDraft"]);
  window.dispatchEvent(new window.Event("pagehide"));
  assert.equal(streams[0].closed, true);
  window.close();
});

test("Served viewer speaks a fact in each of its readings, and keeps the chosen one", async () => {
  const { fetch, Source, streams, state } = fixture();
  const { commands, fields, ...fact } = item("Original");
  state.doc = { ...fact, kind: "fact" };
  const read = name => readFileSync(resolve(__dirname, "../java-runner", name), "utf8");
  const html = read("browser.html").replace("/* AREST_RESOURCE_CLIENT */", read("resource-client.mjs"));
  const { window } = new JSDOM(html, { url: "http://127.0.0.1/Records/one", runScripts: "outside-only" });
  Object.assign(window, { fetch, EventSource: Source, matchMedia: () => ({ matches: false }) });
  const find = selector => window.document.querySelector(selector);
  window.eval(find("script[type=module]").textContent.replaceAll(/^export /gm, ""));
  await tick();
  assert.equal(find(".statement p").textContent, "one has name Original.");
  const select = find(".statement select");
  select.value = "back";
  select.dispatchEvent(new window.Event("change"));
  state.doc = { ...state.doc, state: "Changed" };
  streams[0].emit();
  await tick();
  assert.equal(find(".state").textContent, "Changed");
  assert.equal(find(".statement select").value, "back");
  assert.equal(find(".statement p").textContent, "Original names one.");
  window.dispatchEvent(new window.Event("pagehide"));
  window.close();
});

test("React refreshes a subscribed form, requires review, submits the current witness and releases the stream", async () => {
  const { fetch, Source, posts, streams, state } = fixture();
  const { window } = new JSDOM("<main></main>", { url: "http://127.0.0.1/" });
  Object.assign(globalThis, { window, document: window.document, IS_REACT_ACT_ENVIRONMENT: true });
  const React = require("react");
  const { createRoot } = require("react-dom/client");
  const { createArestReact } = await import("./resource.mjs");
  const { Resource } = createArestReact(React);
  const { act } = React;
  const find = selector => document.querySelector(selector);
  const root = createRoot(find("main"));
  await act(async () => {
    root.render(React.createElement(Resource, { path, EventSource: Source, fetch }));
  });
  assert.equal(streams[0].url, "/events/Records/one");
  const input = find("form input");
  assert.equal(input.value, "Original");
  await act(async () => {
    Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, "value").set.call(input, "Draft");
    input.dispatchEvent(new window.Event("input", { bubbles: true }));
  });
  state.doc = item("Other");
  await act(async () => streams[0].emit());
  assert.equal(find("form input").value, "Draft");
  assert.equal(find("form button[type=submit]").disabled, true);
  await act(async () => find("form [role=alert] button").click());
  await act(async () => find("form button[type=submit]").click());
  assert.deepEqual(posts, [["/submit", [path, "update", [["name", "Other"]], [["name", "Draft"]]]]]);
  const design = [
    ["active", [["Control", "switch"], ["Items", ["T"]]]],
    ["category", [["Control", "selectlist"], ["Items", ["Left", "Right"]]]],
    ["note", [["Control", "textarea"], ["TextCompletion", "auto-capitalize offer-suggestions"]]],
    ["price", [["Control", "textbox"], ["KeyboardType", "decimal"], ["KeyboardReturnType", "next"],
      ["NextField", "note"], ["Expression", "[0-9]+"]]],
    ["date", [["Control", "datepicker"]]],
    ["time", [["Control", "timepicker"]]]
  ];
  const fields = design.map(([key]) => [key, key, key === "active" ? "T" : "", "F"]);
  state.doc = {
    ...item("Draft", [field("Other", { Value: "other", Called: "The other", Path: ["Records", "other"], Rules: ["The rule."] })]),
    references: [["Other", ["Records", "other"]]], explanations: [["1", "The rule."]],
    commands: [Object.entries({ title: "Save changes", operation: "update", fields, design,
      submit: ["submit", path, "update", []], confirmation: "" })]
  };
  await act(async () => streams[0].emit());
  assert.equal(find("[role=switch]").checked, true);
  assert.equal(find("form select").options.length, 3);
  assert.equal(find("form textarea").getAttribute("autocorrect"), "on");
  assert.equal(find("form textarea").getAttribute("autocapitalize"), "sentences");
  assert.equal(find("input[name=price]").getAttribute("inputmode"), "decimal");
  assert.ok(find("input[type=date]"));
  assert.ok(find("input[type=time]"));
  assert.equal(find("dd details p").textContent, "The rule.");
  assert.equal(find("dd a").href, "http://127.0.0.1/Records/other");
  assert.equal(find("dd a").textContent, "The other");
  assert.ok(!find("li"));
  find("form").closest("details").open = true;
  find("input[name=price]").focus();
  await act(async () => {
    find("input[name=price]").dispatchEvent(new window.KeyboardEvent("keydown", { key: "Enter", bubbles: true }));
  });
  assert.equal(document.activeElement.tagName, "TEXTAREA");
  await act(async () => find("[role=switch]").click());
  assert.equal(find("[role=switch]").checked, false);
  state.doc = { kind: "collection", path, links: [["Listed only", []],
    ...Array.from({ length: 31 }, (_, i) => ["Row " + i, ["Records", String(i)]])] };
  await act(async () => streams[0].emit());
  assert.ok(!find("form"));
  assert.equal(find("li").textContent, "Listed only");
  assert.ok(!find("li:first-child a"));
  assert.ok(!find("li:first-child input"));
  assert.equal(document.querySelectorAll("li").length, 25);
  await act(async () => find("input[aria-label='Select Row 0']").click());
  assert.equal(find("[aria-label='Selected entries'] strong").textContent, "1 selected");
  await act(async () => find("nav[aria-label='Values pages'] button:last-child").click());
  assert.equal(document.querySelectorAll("li").length, 7);
  await act(async () => find("li input[type=checkbox]").click());
  assert.equal(find("[aria-label='Selected entries'] strong").textContent, "2 selected");
  await act(async () => find("[aria-label='Selected entries'] button:last-child").click());
  assert.ok(!find("[aria-label='Selected entries']"));
  await act(async () => root.unmount());
  assert.equal(streams[0].closed, true);
  window.close();
});
