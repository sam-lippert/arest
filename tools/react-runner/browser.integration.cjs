// Headless Chromium against a disposable generated app. See README.md.
const { test } = require("node:test");
const assert = require("node:assert/strict");
const { randomBytes } = require("node:crypto");
const { spawn, execFileSync } = require("node:child_process");
const { once } = require("node:events");
const { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } = require("node:fs");
const { join, resolve, delimiter, dirname } = require("node:path");
const { tmpdir } = require("node:os");
const { createInterface } = require("node:readline");
const { chromium, expect } = require("@playwright/test");

const tools = resolve(__dirname, "..");
const build = realpathSync(join(tools, "lean-host/.lake/build"));
const classpath = ["java-runner", "lib/sqlite-jdbc.jar", "lib/slf4j-api.jar"].map(p => join(tools, p)).join(delimiter);
const java = ["-Xss512m", "-Xmx4g", "-cp", classpath];
const snapshots = process.argv.includes("--screenshots") && mkdtempSync(join(tmpdir(), "arest-ui-"));
const readings = `
Domain 'Shelf' has Description 'A collection of books.'.

Book(.id) is an entity type.
Book Title is a value type.
Book has Book Title / Book Title names Book.
  Each Book has at most one Book Title.
Book Genre is a value type.
  The possible values of Book Genre are 'History', 'Fiction'.
Book has Book Genre.
  Each Book has at most one Book Genre.
Book is illustrated.
Book Memo is a value type.
  The data type of Book Memo is largeText.
Book has Book Memo.
  Each Book has at most one Book Memo.
Publication Date is a value type.
  The data type of Publication Date is date.
Book has Publication Date.
  Each Book has at most one Publication Date.
`;

function compile(cwd) {
  const env = Object.fromEntries(["SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME"]
    .filter(k => process.env[k]).map(k => [k, process.env[k]]));
  env.AREST_BASE = resolve(tools, "../lambda/base");
  env.AREST_CENSUS = join(build, "bin", process.platform === "win32" ? "readings-census.exe" : "readings-census");
  env.CENSUS_METAMODEL = resolve(tools, "../metamodel");
  env.AREST_MASTER_KEY = randomBytes(32).toString("hex");
  const app = join(cwd, "app"), store = join(cwd, "compiled");
  mkdirSync(app);
  writeFileSync(join(app, "package.json"), "{}");
  writeFileSync(join(app, "shelf.md"), readings);
  execFileSync("java", [...java, "Compile", app, store], { cwd, env, timeout: 180000, windowsHide: true });
  return spawn("java", [...java, "Host", store, "--http", "0"], {
    cwd, env, windowsHide: true, stdio: ["ignore", "ignore", "pipe"]
  });
}

async function hostAddress(host) {
  const lines = createInterface(host.stderr);
  let output = "";
  const timeout = setTimeout(() => host.kill(), 60000);
  try {
    for await (const line of lines) {
      const match = line.match(/HTTP on 127\.0\.0\.1:(\d+)/);
      if (match) return "http://127.0.0.1:" + match[1];
      output += line + "\n";
    }
    throw Error(output || "Host timed out");
  } finally {
    clearTimeout(timeout);
    host.stderr.resume();
  }
}

test("Two live tabs follow generated CRUDL offers and review concurrent changes", async () => {
  const cwd = mkdtempSync(join(build, "browser-"));
  let host, browser;
  try {
    host = compile(cwd);
    const origin = await hostAddress(host);
    browser = await chromium.launch({ headless: true });
    const context = await browser.newContext();
    const errors = [];
    context.on("page", tab => tab.on("pageerror", error => errors.push(error.message)));
    async function commit(tab, button) {
      const invalid = await button.locator("..").locator(":invalid").evaluateAll(nodes =>
        nodes.map(node => [node.name, node.validationMessage]));
      assert.deepEqual(invalid, []);
      const submitted = tab.waitForRequest(request =>
        request.method() === "POST" && request.url() === origin + "/submit", { timeout: 15000 });
      await button.click();
      const request = await submitted;
      const result = await request.response();
      assert.ok(result, JSON.stringify(request.failure()));
      const body = await result.json();
      assert.equal(body.outcome, "committed", JSON.stringify({
        request: result.request().postDataJSON(), status: result.status(), body, errors
      }));
    }
    const first = await context.newPage();
    await first.goto(origin);
    await first.getByRole("searchbox", { name: "Search collections" }).fill("Book");
    await first.locator(".card").filter({ hasText: /^Book\/Book$/ }).click();
    await first.locator(".commands summary").click();
    const id = "shelf + /42 β";
    await first.locator("input[name=id]").fill(id);
    const title = tab => tab.locator("input[name=BookHasBookTitle]");
    const field = (tab, name) => tab.locator(".record").filter({ has: tab.locator("dt").getByText(name, { exact: true }) }).locator("dd");
    const edit = tab => tab.getByRole("button", { name: "Edit", exact: true });
    const genre = tab => tab.locator("select[name=BookHasBookGenre]");
    const illustrated = tab => tab.getByRole("switch");
    const memo = tab => tab.locator("textarea[name=BookHasBookMemo]");
    const date = tab => tab.locator("input[type=date][name=BookHasPublicationDate]");
    await expect(genre(first)).toBeVisible();
    await expect(illustrated(first)).toBeVisible();
    await expect(memo(first)).toBeVisible();
    await expect(date(first)).toBeVisible();
    await expect(title(first).locator("..")).toHaveText("Book Title (optional)");
    await title(first).fill("First");
    await genre(first).selectOption("History");
    await illustrated(first).check();
    await memo(first).fill("First line\nSecond line");
    await date(first).fill("2026-06-12");
    await commit(first, first.getByRole("button", { name: "Create", exact: true }));
    await expect(first.locator("h1")).toHaveText("First");
    // The entity's page is its fields, each by its type, and lists no facts.
    for (const [name, text] of [["Id", id], ["Book Title", "First"], ["Book Genre", "History"], ["Illustrated", "Yes"],
      ["Book Memo", "First line\nSecond line"]]) await expect(field(first, name)).toHaveText(text);
    await expect(field(first, "Publication Date").locator("time")).toHaveAttribute("datetime", "2026-06-12");
    await expect(first.locator(".statement")).toHaveCount(0);
    await expect(first.locator("#live")).toHaveText("Live");
    const second = await context.newPage();
    await second.goto(first.url());
    await expect(second.locator("#live")).toHaveText("Live");
    for (const tab of [first, second]) {
      await edit(tab).click();
      await expect(title(tab)).toHaveValue("First");
      await expect(genre(tab)).toHaveValue("History");
      await expect(illustrated(tab)).toBeChecked();
      await expect(memo(tab)).toHaveValue("First line\nSecond line");
      await expect(date(tab)).toHaveValue("2026-06-12");
    }
    const save = tab => tab.getByRole("button", { name: "Save changes", exact: true });
    await title(second).fill("Draft");
    await title(first).fill("Second");
    await commit(first, save(first));
    await expect(first.locator(".feedback")).toContainText("Saved changes to “" + id + "”.");
    await expect(field(first, "Book Title")).toHaveText("Second");
    await expect(title(first)).toHaveCount(0);
    await expect(title(second).locator("..")).toContainText("Current value · Second", { timeout: 15000 });
    await expect(title(second)).toHaveValue("Draft");
    await expect(save(second)).toBeDisabled();
    if (snapshots) {
      console.log("Screenshots", snapshots);
      await first.screenshot({ path: join(snapshots, "receipt.png"), fullPage: true });
      await second.screenshot({ path: join(snapshots, "review.png"), fullPage: true });
      await second.setViewportSize({ width: 390, height: 844 });
      await second.screenshot({ path: join(snapshots, "phone.png"), fullPage: true });
    }
    await second.getByRole("button", { name: "Keep my edits" }).click();
    await commit(second, save(second));
    await expect(field(first, "Book Title")).toHaveText("Draft", { timeout: 15000 });
    first.once("dialog", dialog => dialog.accept());
    await commit(first, first.getByRole("button", { name: "Delete", exact: true }));
    await expect(first.locator("h1")).toHaveText("Book");
    const entries = first.getByRole("checkbox", { name: /^Select / });
    await expect(entries).toHaveCount(0);
    await expect(second.locator("h1")).toHaveText("Resource unavailable", { timeout: 15000 });
    await expect(second.locator("form.transition")).toHaveCount(0);

    // A plain list grants no operation. Resolve and review both item offers.
    for (const code of ["one", "two"]) {
      await first.locator(".commands summary").click();
      await first.locator("input[name=id]").fill(code);
      await title(first).fill("Title " + code);
      await commit(first, first.getByRole("button", { name: "Create", exact: true }));
      await first.locator("#crumbs").getByText("Book", { exact: true }).click();
      await expect(first.locator("#live")).toHaveText("Live");
    }
    await first.getByRole("checkbox", { name: "Select Title one", exact: true }).check();
    await first.getByRole("checkbox", { name: "Select Title two", exact: true }).check();
    await first.getByRole("button", { name: "Review selection" }).click();
    const remove = first.getByRole("button", { name: "Delete 2 entries" });
    await expect(remove).toBeVisible({ timeout: 30000 });
    if (snapshots) await first.screenshot({ path: join(snapshots, "selection.png"), fullPage: true });
    const prompts = [];
    first.on("dialog", async dialog => {
      prompts.push(dialog.message());
      await dialog.accept();
    });
    await remove.click();
    await expect(first.locator(".bulk dd")).toHaveText(["Deleted", "Deleted"], { timeout: 60000 });
    await expect(entries).toHaveCount(0);
    assert.equal(prompts.length, 1);
    assert.match(prompts[0], /separate write/);
    assert.deepEqual(errors, []);
  } finally {
    await browser?.close();
    if (host && host.exitCode === null && host.signalCode === null) {
      const ended = once(host, "exit");
      host.kill();
      await ended;
    }
    assert.equal(realpathSync(cwd), cwd);
    assert.equal(dirname(cwd), build);
    rmSync(cwd, { recursive: true, maxRetries: 3 });
  }
});
