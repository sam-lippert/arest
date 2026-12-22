// A request sent and its reply waited for inside a call: JavaScript answers a request later and a registered function
// answers now, so another thread sends it and this one sleeps until the reply is there. A host that cannot sleep
// applies the call again instead (settled in registrations.js).
"use strict";
const { Worker, MessageChannel, receiveMessageOnPort, isMainThread, parentPort } = require("worker_threads");
const { reply, LIMIT } = require("./reply.js");

if (!isMainThread && parentPort) parentPort.on("message", async ({ request, port, done }) => {
  port.postMessage(await reply(request));
  Atomics.store(done, 0, 1);
  Atomics.notify(done, 0);
});

let sender;
// <status, text>
function send(request) {
  if (!sender) { sender = new Worker(__filename); sender.unref(); }
  const { port1, port2 } = new MessageChannel(), done = new Int32Array(new SharedArrayBuffer(4));
  sender.postMessage({ request, port: port2, done }, [port2]);
  const waited = Atomics.wait(done, 0, 0, request.wait + LIMIT + 5000);
  const got = waited === "timed-out" ? undefined : receiveMessageOnPort(port1);
  port1.close();
  return got ? got.message : ["0", "no reply in " + LIMIT / 1000 + " seconds"];
}

module.exports = { send };
