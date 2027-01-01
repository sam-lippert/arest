// The grid of an app that says its layout as facts (lambda/layout), for a host that draws widgets of its own. The caller
// measures its own children under each constraint that it is asked about, and only the answers cross back into lambda.
// What is under way stays in the call, so that two of one surface do not meet.
const { resolve } = require("node:path");
const { load, Ev } = require("./arest.js");

// The facts that a layout is read from: each fact type that lambda/layout names, with the rows ask gives of it. For an
// app that host.js serves, ask is (name) => host.invoke("verb:query", caller, [name]).
function facts(ask) {
  load(resolve(__dirname, "../../lambda/layout"));
  return Ev("layout:reads", "").map((name) => [name, ask(name)]);
}

// Once for each state of the design. Only the structure is kept for another size, and no measurement is.
function prepare(facts, grid) {
  const plan = Ev("layout:instruction", [grid, facts]);
  if (plan === "#") throw new Error("Invalid grid design");
  return {
    bindings: structuredClone(plan[1]),
    missing: (registered) => structuredClone(Ev("layout:missing", [plan, registered])),
    arrange: (bounds, measure) => arrange(plan, bounds, measure),
  };
}

async function arrange(plan, { width, height, rowCapacity }, measure) {
  let state = Ev("layout:open", [plan, width, height, rowCapacity]);
  if (state === "#") throw new Error("Grid does not fit the supplied limits");
  while (state[0] !== "placed") {
    const answers = [];
    for (const request of state[1]) {
      const [id, maxWidth, maxHeight] = request;
      answers.push([request, await measure(id, maxWidth, maxHeight)]);
    }
    state = Ev("layout:reply", [state, answers]);
    if (state === "#") throw new Error("Grid rejected a measurement or allocation");
  }
  return { columns: state[1][0], rows: state[1][1], frames: state[2] };
}

module.exports = { facts, prepare };
