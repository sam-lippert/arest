import {
  createResourceClient, fieldControl, inputValue, fieldIssue, fieldReturn, linkPage, listEntries, dateText, shownItems, entityFields, shownValue
} from "../java-runner/resource-client.mjs";

// Supply the application's own React (18+). No bundler, router, JSX transform,
// or second React copy is needed by this adapter.
export function createArestReact(React) {
  const { createElement: h, useMemo, useEffect, useSyncExternalStore, useState } = React;

  function useResource({ base = "/", path = [], fetch, EventSource } = {}) {
    const client = useMemo(() => createResourceClient({ base, fetch, EventSource }), [base, fetch, EventSource]);
    const location = JSON.stringify(path);
    const state = useSyncExternalStore(client.subscribe, client.getSnapshot, client.getSnapshot);
    useEffect(() => {
      client.open(JSON.parse(location));
      return client.close;
    }, [client, location]);
    return { client, ...state };
  }

  function Field({ binding, offer, client }) {
    const { tag, props, options } = fieldControl(binding);
    const { role, label, value, initial, design } = binding;
    const change = event => {
      const next = inputValue(event.target);
      event.target.setCustomValidity(fieldIssue(binding, next));
      client.edit(offer.key, role, next);
    };
    const control = h(tag, { ...props, onChange: change, onKeyDown: event => fieldReturn(event, design),
      ref: node => { if (node) node.setCustomValidity(fieldIssue(binding)); } },
      options?.map(([v, text]) => h("option", { key: v, value: v }, text)));
    return h(React.Fragment, null,
      h("label", null, label + (props.required ? "" : " (optional)"), control,
        offer.review && value !== initial && h("small", null, design.Control === "passwordbox"
          ? "The saved value changed." : "Current value · " + (initial || "Empty"))),
      design.Control === "slider" && h("input", { type: "range", min: props.min, max: props.max,
        step: "any", "aria-label": label + " slider", value, onChange: change }));
  }

  function Form({ client, offer, disabled, confirm }) {
    const { fields, title, key, review, source } = offer;
    const submit = event => {
      event.preventDefault();
      if (!disabled) client.submit(key, confirm);
    };
    const form = h("form", { onSubmit: submit, "aria-label": title },
      h("fieldset", { disabled },
        h("legend", null, offer.command ? title : title + " → " + source.to),
        fields.map(binding => h(Field, { key: binding.role, binding, offer, client })),
        review && h("div", { role: "alert" },
          h("p", null, "This resource changed while you were editing. Review your entries."),
          h("button", { type: "button", onClick: () => client.review(key) }, "Keep my edits"),
          h("button", { type: "button", onClick: () => client.review(key, true) }, "Use current values")),
        h("button", { type: "submit", disabled: review }, title)));
    return offer.command && fields.length
      ? h("details", null, h("summary", null, offer.heading), form) : form;
  }

  function Reading({ choices, index, row, explanations }) {
    const [selected, select] = useState("");
    const [id, words] = choices?.find(([key]) => key === selected) || choices?.[0] || ["", [row.join(" · ")]];
    const rules = explanations.filter(([n]) => Number(n) === index + 1);
    return h("li", null, h("span", { "aria-live": "polite" },
      words.map((word, i) => i % 2 ? h("strong", { key: i }, " " + word + (words[i + 1] ? " " : "")) : word),
      /[.!?]$/.test(words.join("").trimEnd()) ? "" : "."),
      choices?.length > 1 && h("select", { value: id, "aria-label": "Reading for fact " + (index + 1),
        onChange: event => select(event.target.value) }, choices.map(([key], i) =>
        h("option", { key, value: key }, i ? "Alternate " + i : "Primary reading"))),
      rules.length > 0 && h("details", null, h("summary", null, "Why this fact?"),
        rules.map(([, text], i) => h("p", { key: i, style: { whiteSpace: "pre-wrap" } }, text))));
  }

  // An entity is its fields, each drawn by its type. A field of many values shows the first of them, and leads to its list.
  function Fields({ resource, lists, link, hidden }) {
    const few = 8;
    const value = field => {
      const { text, href, moment } = shownValue(field);
      if (field.Path) return link(text, field.Path);
      if (href) return h("a", { href, rel: "noopener noreferrer", target: href.startsWith("http") ? "_blank" : undefined }, text);
      if (moment) return h("time", { dateTime: moment }, text);
      return h("span", { style: { whiteSpace: "pre-wrap" } }, text);
    };
    const entries = field => listEntries(field.page);
    const fields = entityFields(resource, lists).filter(f => f.List ? entries(f).length : !hidden.has(f.name));
    const creates = entityFields(resource, lists).filter(f => (f.page?.commands || [])
      .some(pairs => pairs.some(([k, v]) => k === "operation" && v === "create")));
    return h(React.Fragment, null,
      fields.length > 0 && h("dl", null, fields.map(field => h("div", { key: field.name + field.Text, title: field.Type },
        h("dt", null, field.Text),
        h("dd", null, !field.List ? value(field) : h("ul", null,
          entries(field).slice(0, few).map(([name, target, { Text = name, Subtext, DateText, MessageText } = {}]) =>
            h("li", { key: name }, target.length ? link(Text, target) : Text,
              DateText && h("time", { dateTime: DateText }, " ", dateText(DateText)),
              [Subtext, MessageText].filter(Boolean).map((text, i) => h("div", { key: i }, text)))),
          entries(field).length > few && h("li", null, link("Show all " + entries(field).length, field.List))),
        field.Rules && h("details", null, h("summary", null, "Why?"),
          field.Rules.map((text, i) => h("p", { key: i, style: { whiteSpace: "pre-wrap" } }, text))))))),
      creates.length > 0 && h("details", null, h("summary", null, "Add"),
        h("ul", null, creates.map(f => h("li", { key: f.name }, link(f.Text, f.List))))));
  }

  function Selection({ client, selected, deletion, confirm, disabled }) {
    if (!selected.length && !deletion) return null;
    const { phase, rows, count } = deletion || {};
    const caption = phase === "checking" ? "Checking available actions…" : phase === "deleting" ? "Deleting…" :
      phase === "complete" ? "Deletion results" : selected.length + " selected";
    return h("section", { "aria-label": "Selected entries", "aria-live": "polite" },
      h("strong", null, caption),
      phase !== "complete" && h("button", { type: "button", disabled, onClick: client.reviewDeletes }, "Review selection"),
      h("button", { type: "button", disabled, onClick: client.clearSelection },
        phase === "complete" ? "Dismiss" : "Clear selection"),
      phase === "expired" && h("p", null, "The list changed. Review the selection again."),
      rows?.length > 0 && h("dl", null, rows.map(({ label, message }, i) =>
        h("div", { key: i }, h("dt", null, label), h("dd", null, message)))),
      phase === "review" && count > 0 && h(React.Fragment, null,
        h("p", null, "Each deletion is separate. If one fails, earlier changes remain saved."),
        h("button", { type: "button", disabled, onClick: () => client.deleteReviewed(confirm) },
          "Delete " + count + (count === 1 ? " entry" : " entries"))));
  }

  function Links({ rows, title, link, selection }) {
    const dated = rows.some(row => row[2]?.DateText);
    const [options, setOptions] = useState({ query: "", order: dated ? "new" : "", size: 25, page: 0 });
    const result = linkPage(rows, options);
    const update = change => setOptions({ ...options, page: 0, ...change });
    return h("section", null, h("h2", null, title + " (" + result.total + ")"),
      h("input", { type: "search", "aria-label": "Filter " + title, placeholder: "Filter values",
        value: options.query, onChange: event => update({ query: event.target.value }) }),
      h("select", { value: options.order, "aria-label": "Sort " + title,
        onChange: event => update({ order: event.target.value }) },
        h("option", { value: "" }, "Server order"), h("option", { value: "asc" }, "A to Z"),
        h("option", { value: "desc" }, "Z to A"),
        dated && h("option", { value: "new" }, "Newest first"), dated && h("option", { value: "old" }, "Oldest first")),
      selection && h(Selection, selection),
      result.total ? h("ul", null, result.rows.map(([label, target, item]) =>
        h("li", { key: JSON.stringify([label, target]) },
          selection && target.length > 0 && selection.client.address(target) && h("input", {
            type: "checkbox", "aria-label": "Select " + (item?.Text ?? label), disabled: selection.disabled,
            checked: selection.selected.includes(selection.client.address(target)),
            onChange: () => selection.client.selectEntry(target)
          }), target.length ? link(item?.Text ?? label, target) : label,
          item?.DateText && h("time", null, " ", dateText(item.DateText)),
          [item?.Subtext, item?.MessageText].filter(Boolean).map((text, i) => h("div", { key: i }, text)))))
        : h("p", null, rows.length ? "No values match your search." : "No values here yet."),
      result.total > 25 && h("nav", { "aria-label": title + " pages" },
        h("select", { value: options.size, "aria-label": title + " per page",
          onChange: event => update({ size: Number(event.target.value) }) },
          [25, 50, 100].map(n => h("option", { key: n, value: n }, n + " per page"))),
        h("button", { type: "button", disabled: result.page === 0,
          onClick: () => update({ page: result.page - 1 }) }, "Previous"),
        h("span", { role: "status" }, "Page " + (result.page + 1) + " of " + result.pages),
        h("button", { type: "button", disabled: result.page + 1 === result.pages,
          onClick: () => update({ page: result.page + 1 }) }, "Next")));
  }

  function Resource({ confirm = message => globalThis.confirm(message), ...options } = {}) {
    const { client, resource, lists, forms, busy, feedback, live, path, selected, deletion } = useResource(options);
    const link = (label, target) => {
      const href = client.address(target);
      if (!href) return label;
      return h("a", { href, onClick: event => {
        if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        event.preventDefault();
        if (client.hasDraft() && !confirm("Discard unsaved changes and leave this resource?")) return;
        client.open(target);
      } }, label);
    };
    const section = (heading, rows) => rows.length > 0 && h("section", null, h("h2", null, heading), rows);
    const { kind, state, facts = [], links = [], actions = [], readings = [],
      explanations = [], references = [] } = resource || {};
    const own = kind === "item" && shownItems(resource).get("") || {};
    const title = kind === "root" ? "Collections" : own.Text || path.at(-1);
    const rows = facts.flatMap(([, tuples]) => tuples);
    const forecast = actions.map(row => Object.fromEntries(row)).filter(action => !action.submit);
    return h("article", { className: "arest-resource", "aria-busy": busy },
      h("header", null,
        h("nav", { "aria-label": "Breadcrumb" }, ["Resources", ...path].map((label, i) =>
          h("span", { key: i }, i ? " / " : "", i < path.length ? link(label, path.slice(0, i))
            : h("span", { "aria-current": "page" }, label)))),
        h("button", { type: "button", onClick: client.refresh, disabled: busy }, "Refresh"),
        h("span", { role: "status" }, { off: "Manual refresh", live: "Live", connecting: "Connecting",
          reconnecting: "Reconnecting" }[live])),
      feedback && h("div", { role: feedback.problem ? "alert" : "status" }, feedback.message,
        feedback.details.map((message, i) => h("p", { key: i }, message))),
      !resource && busy && h("p", null, "Loading resources…"),
      kind === "error" ? h("p", { role: "alert" }, "Resource unavailable. ", link("All collections", [])) :
      resource && h(React.Fragment, null,
        h("h1", null, title), state && h("p", null, "Current status · ", h("strong", null, state)),
        kind === "item" && h(Fields, { resource, lists, link, hidden: new Set(state ? ["Status"] : []) }),
        kind !== "item" && rows.length > 0 && h("section", null, h("h2", null, "Facts"),
          h("ul", null, rows.map((row, i) => h(Reading, { key: JSON.stringify([row, i]),
            choices: readings[i], row, index: i, explanations })))),
        section("Actions", forms.map(offer => h(Form, { key: offer.key, offer, client, confirm,
          disabled: busy || !!feedback?.reload }))),
        section("Transition forecast", forecast.map(a => h("p", { key: a.transition }, a.transition + " → " + a.to))),
        state && !actions.length && h("p", null, "No transitions available."),
        kind === "item" ? null : links.length || deletion ? h(Links, { key: client.address(path), rows: listEntries(resource), link,
          selection: (kind === "collection" || kind === "prefix") &&
            { client, selected, deletion, confirm, disabled: busy || !!feedback?.reload },
          title: kind === "root" ? "Directory" : "Values" })
          : (kind === "collection" || kind === "prefix") && h("p", null, "No values here yet."),
        kind !== "item" && references.length > 0 && h(Links, { key: "refs" + client.address(path), rows: references, link,
          title: kind === "fact" ? "About" : "Related lists" })));
  }

  return { useResource, Resource };
}
