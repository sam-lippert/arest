// The caller supplies a measurement of its own child under each requested
// constraint. Only the answers cross back into lambda. Keep the continuation
// local to this call, even when two calls concern the same surface.
const { resolve } = require('node:path');
const { load, Ev } = require('./arest.js');

function loadLayout() {
  for (const name of ['kernel.layout', 'kernel.placement', 'kernel.measure', 'kernel.design']) {
    load(resolve(__dirname, '../..', name));
  }
}

// Prepare once per design snapshot. Only the structural plan survives a
// resize. Neither the snapshot nor a measurement is cached by this host.
function prepare(db, grid) {
  const plan = Ev('k:grid_instruction', [grid, db]);
  if (plan === '#') throw new Error('Invalid grid design');
  return {
    bindings: structuredClone(plan[1]),
    missing: registered => structuredClone(Ev('k:grid_missing', [plan, registered])),
    arrange: (bounds, measure) => arrange(plan, bounds, measure),
  };
}

async function arrange(plan, { width, height, rowCapacity }, measure) {
  let state = Ev('k:grid_open', [plan, width, height, rowCapacity]);
  if (state === '#') throw new Error('Grid does not fit the supplied limits');
  while (state[0] !== 'placed') {
    const answers = [];
    for (const request of state[1]) {
      const [id, maxWidth, maxHeight] = request;
      answers.push([request, await measure(id, maxWidth, maxHeight)]);
    }
    state = Ev('k:grid_reply', [state, answers]);
    if (state === '#') throw new Error('Grid rejected a measurement or allocation');
  }
  return { columns: state[1][0], rows: state[1][1], frames: state[2] };
}

module.exports = { loadLayout, prepare };
