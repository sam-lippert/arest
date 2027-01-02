// Shared by the HTTP viewer and React. All addresses are relative to the
// selected app. A literal slash inside a role value is part of that value.
export function resourceAddress(base, path) {
  if (!Array.isArray(path) || path.some(part => typeof part !== "string" || !part ||
      part === "." || part === ".." || /[\x00-\x1f\x7f]/.test(part))) return null;
  return base + path.map(encodeURIComponent).join("/");
}

// What the server says that a page, an entry, a fact type or an action shows, by its name. The page's own is at "".
export const shownItems = doc => new Map((doc?.items || []).map(([name, shown]) => [name, Object.fromEntries(shown)]));

// The entries of a list, [name, path, item]. The item is what the server says
// that an entry shows beside its name: a Text, Subtext, DateText and MessageText,
// each where the caller may read a value that fills it.
export function listEntries(doc) {
  const items = shownItems(doc);
  return (doc?.links || []).map(([name, path]) => items.has(name) ? [name, path, items.get(name)] : [name, path]);
}

// The fields of an entity's page, each with its Text, Type and Control, and with its Value or the List that holds its
// values. lists has the pages that those lead to, as far as they are read. A list is given as the field's page. Another
// page of the same entity, as another of its types, is no list: its fields are the entity's too.
export function entityFields(doc, lists = new Map()) {
  const seen = new Set([JSON.stringify(doc?.path)]), fields = [];
  (function add(page) {
    for (const [name, said] of page?.fields || []) {
      const field = { name, ...Object.fromEntries(said) };
      const key = JSON.stringify(field.List ?? [field.Text, field.Value, field.Path]);
      if (seen.has(key)) continue;
      seen.add(key);
      const list = field.List && lists.get(key);
      if (list?.kind === "item") add(list);
      else fields.push(list ? { ...field, page: list } : field);
    }
  })(doc);
  return fields;
}

// A value as its type is read: what it says, and the address that it is, where it is one. A type without a format says
// nothing of that, and then the value itself does.
export function shownValue({ Value, Called, Control, JSONFormat, Format }) {
  if (Control === "switch") return { text: "Yes" };
  if (Control === "passwordbox") return { text: "••••••••" };
  const text = Called || dateText(Value);
  if (!Called && text !== Value) return { text, moment: Value };
  const formats = [JSONFormat, Format].filter(Boolean), is = (...names) => !formats.length || formats.some(f => names.includes(f));
  if (is("email") && /^[^\s@<>?&]+@[^\s@<>?&]+\.[^\s@<>?&]+$/.test(Value)) return { text, href: "mailto:" + Value };
  if (is("uri", "url") && /^https?:\/\/\S+$/i.test(Value)) return { text, href: Value };
  if (formats.length && is("phone", "tel") && /^\+?[\d\s().-]+$/.test(Value)) return { text, href: "tel:" + Value.replace(/[^\d+]/g, "") };
  return { text, long: Control === "textarea" || /\n/.test(text) || text.length > 160 };
}

// A date or a moment in the reader's own words. Any other value is shown as it is.
export function dateText(value) {
  const [, , , , time, zone] = /^(\d{4})-(\d\d)-(\d\d)([T ]\d\d:\d\d(?::\d\d(?:\.\d+)?)?(Z|[+-]\d\d:?\d\d)?)?$/.exec(value) || [,,,, null];
  if (time === null) return value;
  const date = new Date(time ? value.replace(" ", "T") : value + "T00:00:00");
  return Number.isNaN(date.getTime()) ? value :
    new Intl.DateTimeFormat(undefined, { dateStyle: "medium", ...(time && zone && { timeStyle: "short" }) }).format(date);
}

// The server has already selected and ordered these rows. Local search,
// ordering and page boundaries never generate addresses or widen that set.
export function linkPage(rows, { query = "", order = "", page = 0, size = 25 } = {}) {
  const term = query.trim().toLocaleLowerCase();
  const matches = term ? rows.filter(([label, , item]) => [label, ...Object.values(item || {})]
    .some(text => String(text).toLocaleLowerCase().includes(term))) : rows;
  let sorted = matches;
  if (order === "asc" || order === "desc") {
    const compare = new Intl.Collator(undefined, { numeric: true, sensitivity: "base" }).compare;
    const name = ([label, , item]) => item?.Text ?? label;
    sorted = matches.slice().sort((a, b) => order === "asc" ? compare(name(a), name(b)) : compare(name(b), name(a)));
  } else if (order === "new" || order === "old") {
    // Written with the year first, dates sort as text. An entry without one is last.
    const date = row => row[2]?.DateText ?? "";
    sorted = matches.slice().sort((a, b) => {
      const [x, y] = [date(a), date(b)];
      return !x || !y ? !x - !y : (x < y ? -1 : x > y ? 1 : 0) * (order === "old" ? 1 : -1);
    });
  }
  const total = matches.length;
  const pages = Math.max(1, Math.ceil(total / size));
  const current = Math.max(0, Math.min(page, pages - 1));
  return { rows: sorted.slice(current * size, (current + 1) * size), total, page: current, pages };
}

export function fieldIssue(field, value = field.value) {
  if (field.required && !value) return "Enter a value.";
  if (value && field.design.Items?.length && !field.design.Items.includes(value))
    return "Choose one of the offered values.";
  return "";
}

// Map only known descriptor members to HTML controls. Numeric roles keep
// their lexical values (including leading zeroes) under a keyboard hint.
export function fieldControl(field) {
  const { role, required, value, design: d } = field;
  const props = { name: role, required };
  if (field.own) return { tag: "input", props: { ...props, type: "text", readOnly: true, value } };
  if (d.Control === "switch") {
    return { tag: "input", props: { ...props, type: "checkbox", role: "switch", checked: value === "T" } };
  }
  if (d.Control === "selectlist" && d.Items?.length) {
    const options = [["", required ? "Choose a value" : "No value"], ...d.Items.map(v => [v, v])];
    if (value && !d.Items.includes(value)) options.push([value, "Review this value"]);
    return { tag: "select", props: { ...props, value }, options };
  }
  const tag = d.Control === "textarea" ? "textarea" : "input";
  if (tag === "input") {
    props.type = "text";
    if (d.Control === "passwordbox") props.type = "password";
    if (d.Control === "datepicker" && (!value || /^\d{4}-\d\d-\d\d$/.test(value))) props.type = "date";
    if (d.Control === "timepicker" && (!value || /^\d\d:\d\d(:\d\d(\.\d+)?)?$/.test(value))) {
      props.type = "time";
      props.step = "any";
    }
    if (d.Control === "slider") Object.assign(props, {
      type: "number", min: d.MinValue, max: d.MaxValue, step: "any"
    });
    if (d.Expression) props.pattern = d.Expression;
  }
  props.value = value;
  if (d.Placeholder) props.placeholder = d.Placeholder;
  const mode = { pin: "numeric", number: "numeric", decimal: "decimal", url: "url", email: "email",
    phone: "tel" }[d.KeyboardType];
  if (mode) props.inputMode = mode;
  if (["next", "go"].includes(d.KeyboardReturnType)) props.enterKeyHint = d.KeyboardReturnType;
  const completion = props.type === "password" ? [] : String(d.TextCompletion ?? "").split(" ");
  const suggests = completion.includes("offer-suggestions");
  props.autoComplete = suggests ? "on" : "off";
  props.autoCorrect = suggests ? "on" : "off";
  props.spellCheck = suggests;
  props.autoCapitalize = completion.includes("auto-capitalize") ? "sentences" : "off";
  const align = { left: "left", center: "center", right: "right", justified: "justify" }[d.TextAlignment];
  if (align) props.style = { textAlign: align };
  return { tag, props };
}

export function inputValue(control) {
  if (control.type === "checkbox") return control.checked ? "T" : "";
  return control.value;
}

export function fieldReturn(event, design) {
  if (event.key !== "Enter" || event.isComposing || event.nativeEvent?.isComposing ||
      event.target.tagName !== "INPUT" || !design.KeyboardReturnType) return;
  if (design.KeyboardReturnType === "next") {
    event.preventDefault();
    const next = Array.from(event.target.form.elements).find(input => input.name === design.NextField);
    if (next && !next.disabled) next.focus();
  } else if (design.KeyboardReturnType === "default" && design.HandlesReturn === "T") {
    event.preventDefault();
  }
  // A "go" key uses normal HTML form validation and the offered submit.
}

// Only server offers with a submit link yield a form. A transition forecast
// has no submit link. Column names, visible facts and labels grant no rights.
function offeredForms(doc, previous = []) {
  const result = [];
  const items = shownItems(doc);
  for (const family of ["commands", "actions"]) {
    for (const pairs of doc[family] || []) {
      const source = Object.fromEntries(pairs);
      const { submit, fields, confirmation = "" } = source;
      const command = family === "commands";
      const title = command ? source.title : items.get(source.transition)?.Text || source.transition;
      if (!title || !Array.isArray(submit) || submit.length !== 4 || !resourceAddress("/", [submit[0]]) ||
          !Array.isArray(fields) || typeof confirmation !== "string") continue;
      const key = JSON.stringify([doc.path, family, command ? source.operation : source.transition]);
      const old = previous.find(f => f.key === key);
      const designs = new Map(source.design || []);
      const inputs = fields.map(([role, name, initial = "", required = "T"]) => {
        const draft = old?.fields.find(input => input.role === role);
        const value = draft && draft.value !== draft.initial ? draft.value : initial;
        const repeated = fields.some(([k, label]) => k !== role && label === name);
        const label = repeated ? name + " (role " + role + ")" : name;
        const design = Object.fromEntries(designs.get(role) || []);
        return { role, label, initial, value, required: required !== "F", design };
      });
      const signature = JSON.stringify([submit, fields, source.design]);
      const review = !!old && inputs.some(f => f.value !== f.initial) && (old.review || old.signature !== signature);
      const heading = command && source.operation === "update" ? "Edit" : title;
      result.push({ key, title, heading, command, source, submit, confirmation, fields: inputs, signature, review });
    }
  }
  return result;
}

function issue(message, details = [], reload = false) {
  return { message, problem: true, reload,
    details: details.map(row => Array.isArray(row) ? row[0] : row).filter(s => typeof s === "string") };
}

function receipt(form, before, after) {
  const { operation } = form.source;
  const path = operation === "delete" ? before : after.path;
  const target = path.slice(1).join(" · ") || path[0];
  const verb = operation === "create" ? "Created" : operation === "delete" ? "Deleted" :
    operation === "update" ? "Saved changes to" : "Completed “" + form.title + "” for";
  return verb + " “" + target + "”." + (after.state ? " Current status · " + after.state : "");
}

// Where a person can sign in and has not, the page is nobody's and yields no form. A transition's field that
// already names who is signed in is who acts, so it is shown and not typed.
const nobody = { signIn: false, provider: "", user: "", name: "", open: false };
const who = ({ signIn, provider = "", user = "", name = "", open = false }) =>
  signIn === true ? { signIn, provider, user, name, open: open === true } : nobody;
function personal(forms, person) {
  if (!person.signIn) return forms;
  if (!person.user) return [];
  return forms.map(form => form.command ? form : { ...form,
    fields: form.fields.map(f => f.initial === person.user ? { ...f, own: true, value: f.initial } : f) });
}

export function createResourceClient({
  base = "/", fetch = globalThis.fetch, EventSource = globalThis.EventSource, session = ""
} = {}) {
  if (!/^\/(?:[^/?#\\]+\/)*$/.test(base) || new URL(base, "http://localhost").pathname !== base)
    throw new TypeError("Use an encoded same-origin app path ending in /.");
  const address = path => resourceAddress(base, path);
  const options = { mode: "same-origin", redirect: "error", cache: "no-store" };
  const listeners = new Set();
  const unselected = { selected: [], deletion: null };
  let snapshot = { path: [], resource: null, lists: new Map(), forms: [], busy: false, feedback: null, live: "off", person: nobody, ...unselected };
  let stream, reading, following, writing, outstanding, dirty = false;
  let reviewed;
  function publish(changes) {
    const before = snapshot.resource;
    snapshot = { ...snapshot, ...changes };
    if (address(before?.path ?? []) !== address(snapshot.resource?.path ?? [])) snapshot.lists = new Map();
    for (const listener of listeners) listener();
    if (changes.resource !== undefined) follow();
  }
  function subscribe(listener) {
    listeners.add(listener);
    return () => listeners.delete(listener);
  }
  async function read(path, signal) {
    const url = address(path);
    if (!url) throw new TypeError("Invalid resource path.");
    const response = await fetch(url, { ...options, headers: { Accept: "application/json" }, signal });
    if ([401, 403, 404].includes(response.status)) return { kind: "error", status: response.status, path };
    const doc = await response.json();
    if (!response.ok || !doc?.kind || address(doc.path) !== url) throw new Error("Invalid resource.");
    return doc;
  }
  // An entity's fields of many values stand in lists of their own, which are read as whoever follows their links does.
  // They are shown together once all are read, and what stood there before is shown until then.
  async function follow() {
    following?.abort();
    following = null;
    const { resource } = snapshot;
    if (resource?.kind !== "item") return;
    const request = following = new AbortController();
    const { signal } = request;
    const found = new Map(), own = address(resource.path);
    const wanted = doc => (doc.fields || []).map(([, said]) => said.find(([k]) => k === "List")?.[1]).filter(Boolean);
    const queue = wanted(resource);
    async function work() {
      for (let path; (path = queue.shift());) {
        const key = JSON.stringify(path), url = address(path);
        if (!url || url === own || found.has(key)) continue;
        found.set(key, { kind: "error", path });
        try {
          const doc = await read(path, signal);
          found.set(key, doc);
          if (doc.kind === "item") queue.push(...wanted(doc));
        } catch { if (signal.aborted) return; }
      }
    }
    await Promise.all([work(), work(), work(), work()]);
    if (signal.aborted || following !== request) return;
    if (JSON.stringify([...snapshot.lists]) !== JSON.stringify([...found])) publish({ lists: found });
  }
  // Who this browser is signed in as, at the address that says so. A host that has none serves one caller.
  async function whoami(signal) {
    if (!session) return nobody;
    const response = await fetch(session, { ...options, headers: { Accept: "application/json" }, signal });
    return response.ok ? who(await response.json()) : nobody;
  }
  // A key signs in and an empty one signs out. The key goes to that address once and is not kept here.
  async function sign(key) {
    const response = await fetch(session, { ...options, method: "POST",
      headers: { Accept: "application/json", "Content-Type": "application/json" }, body: JSON.stringify({ key }) });
    if (!response.ok) return response.status;
    publish({ person: who(await response.json()), forms: [] });
    refresh();
    return 0;
  }
  // Where the host can open a page for the person at this machine, signed in as them, it is asked to open this one.
  // This page learns only that it was opened, and shares the session where it is in that same browser.
  async function arrive(page, tries = 10, wait = 800) {
    const response = await fetch(session, { ...options, method: "POST",
      headers: { Accept: "application/json", "Content-Type": "application/json" }, body: JSON.stringify({ open: page }) });
    if (!response.ok) return "refused";
    for (let i = 0; i < tries; i++) {
      await new Promise(done => setTimeout(done, wait));
      const person = await whoami();
      if (!person.user) continue;
      publish({ person, forms: [] });
      refresh();
      return "signed in";
    }
    return "opened";
  }
  const offers = (doc, previous) => personal(offeredForms(doc, previous), snapshot.person);
  function post(form) {
    const [verb, ...bound] = form.submit;
    return fetch(address([verb]), { ...options, method: "POST",
      headers: { Accept: "application/json", "Content-Type": "application/json" },
      body: JSON.stringify([...bound, form.fields.map(f => [f.role, f.value])]) });
  }

  function listed(doc) {
    const entries = new Map();
    if (doc?.kind === "collection" || doc?.kind === "prefix")
      for (const [label, path] of doc.links || [])
        if (path.length && address(path)) entries.set(address(path), { label, path });
    return entries;
  }
  function selectEntry(path) {
    if (snapshot.busy || snapshot.feedback?.reload) return;
    const url = address(path);
    if (!listed(snapshot.resource).has(url)) return;
    const selected = new Set(snapshot.selected);
    if (!selected.delete(url)) selected.add(url);
    reviewed = null;
    publish({ selected: [...selected], deletion: null });
  }
  function clearSelection() {
    if (snapshot.busy) return;
    reviewed = null;
    publish(unselected);
  }

  // A list link only identifies what to inspect. Each deletion needs one
  // unambiguous zero-input offer, bound to this exact path. Keep witnesses
  // private, and discard a review if the current list is invalidated.
  async function inspect(entry) {
    const doc = await read(entry.path);
    if (doc.kind === "error") return { message: doc.status === 404 ? "No longer available" : "Access denied" };
    const deletes = offers(doc).filter(f => f.command && f.source.operation === "delete");
    const form = deletes[0], submit = form?.submit;
    if (deletes.length !== 1 || form.fields.length ||
        (form.source.design !== undefined && (!Array.isArray(form.source.design) || form.source.design.length)) ||
        address(submit[1]) !== address(entry.path) || submit[2] !== "delete" || !Array.isArray(submit[3]) ||
        !submit[3].every(pair => Array.isArray(pair) && pair.length === 2 && pair.every(v => typeof v === "string")))
      return { message: "No eligible delete action" };
    return { form, fingerprint: JSON.stringify([form.signature, form.title, form.confirmation]) };
  }

  async function deleteOne(form) {
    const unconfirmed = "Result unknown. Check before trying again.";
    try {
      const response = await post(form);
      if ([401, 403].includes(response.status)) return "Access denied";
      if (response.status === 404) return "No longer available";
      if (response.status === 409) return "Offer changed. Skipped.";
      if (response.status === 422) return "Refused by the server";
      const doc = await response.json();
      if (response.ok && doc.outcome === "committed" && doc.kind && address(doc.path)) return "Deleted";
    } catch { /* No automatic replay of an uncertain write. */ }
    return unconfirmed;
  }

  function visitSelection(commit, confirm) {
    const { selected, deletion, path } = snapshot;
    if (snapshot.busy || !selected.length || snapshot.feedback?.reload) return;
    const prior = reviewed;
    if (commit && (!prior?.size || deletion?.phase !== "review" ||
        confirm?.("Delete " + prior.size + (prior.size === 1 ? " reviewed entry?" : " reviewed entries?") +
          " Each is a separate write. A failure will not undo earlier deletions.") !== true ||
        reviewed !== prior)) return;
    reviewed = null;
    reading?.abort();
    reading = null;
    dirty = false;
    const rows = [];
    const operation = Promise.resolve().then(async () => {
      const latest = new Map();
      let entries;
      for (const url of selected) {
        if (writing !== operation) return;
        let entry, result;
        // The previous delete can invalidate the list during this item's GET.
        // Recheck both links and offer once if the reviewed witness still
        // matches. A second invalidation skips the item. Never retry a POST.
        for (let attempt = 0; attempt < 2; attempt++) {
          if (!entries || dirty) {
            dirty = false;
            const listing = await read(path);
            if (writing !== operation) return;
            if (listing.kind === "error") {
              publish({ ...unselected, resource: listing, forms: [], feedback: null });
              return;
            }
            entries = listed(listing);
          }
          entry = entries.get(url);
          if (!entry || (commit && !prior.has(url))) break;
          try { result = await inspect(entry); }
          catch { result = { message: "Couldn’t verify the offer. Skipped." }; }
          if (writing !== operation) return;
          if (!commit || !dirty || !result.form || prior.get(url) !== result.fingerprint) break;
        }
        if (!entry) {
          rows.push({ label: "Unlisted entry", message: "Skipped" });
          continue;
        }
        const { label } = entry;
        if (commit && !prior.has(url)) {
          rows.push({ label, message: "Excluded from review" });
          continue;
        }
        if (!result.form) rows.push({ label, message: result.message });
        else if (commit) {
          const message = prior.get(url) === result.fingerprint && !dirty
            ? await deleteOne(result.form) : "Offer changed. Skipped.";
          rows.push({ label, message });
        } else {
          latest.set(url, result.fingerprint);
          rows.push({ label, message: result.form.confirmation || result.form.title, ready: true });
        }
      }
      if (writing !== operation) return;
      const phase = commit ? "complete" : dirty ? "expired" : "review";
      reviewed = phase === "review" ? latest : null;
      publish({ selected: commit ? [] : selected,
        deletion: { phase, rows: phase === "expired" ? [] : rows, count: reviewed?.size || 0 } });
    }).catch(() => {
      if (writing === operation) publish({ selected: [], deletion: commit ? { phase: "complete", rows } : null,
        feedback: issue("Couldn’t verify the list. Check for completed changes before retrying.", [], true) });
    }).finally(() => {
      outstanding = null;
      if (writing === operation) {
        writing = null;
        publish({ busy: false });
        if (commit) dirty = true;
        return flush();
      }
    });
    writing = outstanding = operation;
    publish({ busy: true, deletion: { phase: commit ? "deleting" : "checking", rows: [] } });
    return operation;
  }

  // Invalidation contains no rows. Re-read through normal grants and guards.
  // Fold a burst during a read or a write into a single trailing read.
  function flush() {
    if (dirty && !reading && !writing) return refresh(true);
  }
  function watch(path) {
    stream?.close();
    stream = null;
    dirty = false;
    if (!EventSource) return;
    let source;
    try { source = new EventSource(address(["events", ...path])); }
    catch { return; }
    stream = source;
    publish({ live: "connecting" });
    function invalidate(event) {
      if (source !== stream) return;
      dirty = true;
      if (event.type === "invalidate" && reviewed) {
        reviewed = null;
        publish({ deletion: { phase: "expired", rows: [] } });
      }
      if (snapshot.live !== "live") publish({ live: "live" });
      flush();
    }
    // A fresh read on every ready also covers changes missed on reconnect.
    source.addEventListener("ready", invalidate);
    source.addEventListener("invalidate", invalidate);
    source.onerror = () => {
      if (source === stream) publish({ live: source.readyState === 2 ? "off" : "reconnecting" });
    };
  }
  function close() {
    reviewed = null;
    stream?.close();
    stream = null;
    reading?.abort();
    reading = null;
    following?.abort();
    following = null;
    dirty = false;
    // Never cancel an accepted write. Its answer belongs to the old screen.
    writing = null;
  }
  function open(path) {
    if (!address(path)) throw new TypeError("Invalid resource path.");
    close();
    publish({ path, resource: null, forms: [], feedback: null, busy: true, live: "off", ...unselected });
    const request = refresh();
    watch(path);
    return request;
  }
  async function refresh(background = false) {
    if (writing) return;
    reading?.abort();
    reading = new AbortController();
    const { signal } = reading;
    dirty = false;
    if (!background) publish({ busy: true });
    try {
      if (outstanding) await outstanding;
      if (signal.aborted) return;
      const [doc, person] = await Promise.all([read(snapshot.path, signal), whoami(signal)]);
      if (signal.aborted) return;
      const moved = JSON.stringify(person) !== JSON.stringify(snapshot.person);
      if (moved) publish({ person });
      const same = background && !moved && JSON.stringify(snapshot.resource) === JSON.stringify(doc);
      const feedback = background && doc.kind !== "error" ? snapshot.feedback : null;
      if (!same || feedback !== snapshot.feedback) {
        const links = snapshot.selected.length ? listed(doc) : null;
        reviewed = null;
        publish({ resource: doc, forms: offers(doc, snapshot.forms), feedback,
          selected: snapshot.selected.filter(url => links.has(url)),
          deletion: doc.kind !== "error" && snapshot.deletion?.phase === "complete" ? snapshot.deletion : null });
      } else follow();
    } catch {
      if (!signal.aborted)
        publish({ feedback: issue("Couldn’t refresh this resource. Check the connection and try again.", [], true) });
    } finally {
      if (!signal.aborted) {
        reading = null;
        if (!background) publish({ busy: false });
        flush();
      }
    }
  }
  function edit(key, role, value) {
    if (snapshot.busy) return;
    publish({ forms: snapshot.forms.map(f => f.key !== key ? f : { ...f,
      fields: f.fields.map(field => field.role === role ? { ...field, value } : field) }) });
  }
  function review(key, reset = false) {
    if (snapshot.busy) return;
    publish({ forms: snapshot.forms.map(f => f.key !== key ? f : { ...f, review: false,
      fields: reset ? f.fields.map(field => ({ ...field, value: field.initial })) : f.fields }) });
  }
  function submit(key, confirm) {
    const form = snapshot.forms.find(f => f.key === key);
    if (!form || form.review || snapshot.busy || snapshot.feedback?.reload) return;
    const invalid = form.fields.find(f => fieldIssue(f));
    if (invalid) {
      publish({ feedback: issue(fieldIssue(invalid), [invalid.label]) });
      return;
    }
    if (form.confirmation && !confirm?.(form.confirmation)) return;
    if (reading) {
      reading.abort();
      reading = null;
      dirty = true;
    }
    reviewed = null;
    publish({ busy: true, ...unselected });
    const request = post(form).then(async response => {
      if (writing !== request) return;
      if (response.status === 403 || response.status === 401) {
        publish({ resource: null, forms: [], feedback: issue("Access changed. Refresh to review this resource.", [], true) });
        dirty = true;
        return;
      }
      const next = await response.json();
      if (writing !== request) return;
      const updated = next?.kind && address(next.path);
      if (response.ok && updated && next.outcome === "committed") {
        const moved = updated !== address(snapshot.path);
        const message = receipt(form, snapshot.path, next);
        publish({ path: next.path, resource: next, forms: offers(next, snapshot.forms.filter(f => f.key !== key)),
          feedback: { message, problem: false, details: [] } });
        if (moved) watch(next.path);
      } else if (response.status === 422 || response.status === 409) {
        const same = updated === address(snapshot.path);
        const message = response.status === 422 ? "The server refused this change. Check the requirements." :
          "This action is out of date. Review the resource before trying again.";
        publish({ feedback: issue(message, next.details, !same),
          ...(same && { resource: next, forms: offers(next, snapshot.forms) }) });
      } else throw new Error("Unconfirmed result.");
    }).catch(() => {
      if (writing === request)
        publish({ feedback: issue("Couldn’t confirm the change. Refresh to check before trying again.", [], true) });
    }).finally(() => {
      outstanding = null;
      if (writing === request) {
        writing = null;
        publish({ busy: false });
        flush();
      }
    });
    writing = outstanding = request;
    return request;
  }
  const hasDraft = () => snapshot.forms.some(form => form.fields.some(f => f.value !== f.initial));
  return { address, read, open, close, sign, arrive, refresh: () => refresh(), edit, review, submit, subscribe, hasDraft,
    selectEntry, clearSelection, reviewDeletes: () => visitSelection(false),
    deleteReviewed: confirm => visitSelection(true, confirm),
    getSnapshot: () => snapshot };
}
