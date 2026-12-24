// An MCP server with one tool, schema: readings in FORML 2 in, their relational schema out. It keeps nothing: the
// readings go to a folder of their own, the compiler (tools/lean-host, CENSUS_SCHEMA) answers, and the folder goes.
// What a reading means and what a dialect takes is the compiler's to say. This program carries the text.
//
//   AREST_CENSUS=<readings-census program> CENSUS_METAMODEL=<metamodel folder> \
//   AREST_DIALECTS=<package of the SQL dialects' readings> node server.js
//
// It listens on 127.0.0.1:8788, or at AREST_SCHEMA_HOST and AREST_SCHEMA_PORT. AREST_SCHEMA_ORIGINS names the origins
// a browser may call from, separated by commas; without it no browser may.
'use strict'
const { createServer } = require('node:http')
const { spawn } = require('node:child_process')
const { mkdtemp, writeFile, readFile, rm } = require('node:fs/promises')
const { tmpdir } = require('node:os')
const { join, resolve } = require('node:path')

const need = name => {
  const value = process.env[name]
  if (!value) { console.error(`${name} is not set`); process.exit(2) }
  return resolve(value)
}
const census = need('AREST_CENSUS')
const metamodel = need('CENSUS_METAMODEL')
const dialects = need('AREST_DIALECTS')
const host = process.env.AREST_SCHEMA_HOST || '127.0.0.1'
const port = Number(process.env.AREST_SCHEMA_PORT || 8788)
const origins = (process.env.AREST_SCHEMA_ORIGINS || '').split(',').filter(Boolean)

const MAX_BODY = 256 * 1024
const MAX_WAITING = 8
const MAX_SECONDS = 120
const VERSIONS = ['2024-11-05', '2025-03-26', '2025-06-18', '2025-11-25']

const tool = {
  name: 'schema',
  title: 'Relational schema of readings',
  description: 'Maps a conceptual schema, written as FORML 2 readings, to relational tables by Halpin\'s Rmap. Answers ' +
    'the SQL that creates them, any sentence that could not be read or has no effect, and the constraints and rules ' +
    'that the tables do not hold. Nothing is stored.\n\nExample readings:\nCustomer(.Name) is an entity type.\n' +
    'Order(.Number) is an entity type.\nNumber is a value type.\nThe data type of Number is integer.\n' +
    'Order is placed by Customer.\n  Each Order is placed by exactly one Customer.',
  inputSchema: {
    type: 'object',
    properties: {
      readings: { type: 'string', description: 'The readings, one sentence after another, each ended by a full stop.' },
      dialect: { type: 'string', default: 'PostgreSql', description: 'The SQL dialect, such as PostgreSql, Sqlite or MySql.' }
    },
    required: ['readings'],
    additionalProperties: false
  },
  annotations: { readOnlyHint: true, idempotentHint: true, openWorldHint: false }
}

const compile = (args, env) => new Promise((done, fail) => {
  const child = spawn(census, args, { env, stdio: ['ignore', 'ignore', 'pipe'], timeout: MAX_SECONDS * 1000, windowsHide: true })
  let said = ''
  child.stderr.on('data', part => { said = (said + part).slice(-4000) })
  child.on('error', fail)
  child.on('close', (code, signal) => code === 0 ? done()
    : fail(new Error(signal ? `The compiler took more than ${MAX_SECONDS} seconds.` : said.trim() || `The compiler ended with ${code}.`)))
})

const schema = async (readings, dialect) => {
  const folder = await mkdtemp(join(tmpdir(), 'arest-schema-'))
  try {
    const out = join(folder, 'schema.sql')
    await writeFile(join(folder, 'readings.md'), readings)
    await compile([dialects, folder], {
      PATH: process.env.PATH, SystemRoot: process.env.SystemRoot,
      CENSUS_METAMODEL: metamodel, CENSUS_SCHEMA: out, CENSUS_DIALECT: dialect
    })
    return await readFile(out, 'utf8')
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

// One compile runs at a time: each takes the memory of the whole metamodel.
let last = Promise.resolve()
let waiting = 0
const inTurn = work => {
  if (waiting >= MAX_WAITING) return Promise.reject(new Error('Too many requests are waiting. Try again in a minute.'))
  waiting++
  const mine = last.then(work).finally(() => { waiting-- })
  last = mine.catch(() => {})
  return mine
}

const answer = async (method, params = {}) => {
  if (method === 'initialize') return {
    protocolVersion: VERSIONS.includes(params.protocolVersion) ? params.protocolVersion : VERSIONS[0],
    capabilities: { tools: {} },
    serverInfo: { name: 'arest-schema', version: '1.0.0' }
  }
  if (method === 'ping') return {}
  if (method === 'tools/list') return { tools: [tool] }
  if (method !== 'tools/call') throw { code: -32601, message: `Method not found: ${method}` }
  if (params.name !== tool.name) throw { code: -32602, message: `Unknown tool: ${params.name}` }
  const { readings, dialect = tool.inputSchema.properties.dialect.default } = params.arguments || {}
  if (typeof readings !== 'string' || typeof dialect !== 'string') throw { code: -32602, message: 'readings and dialect are text' }
  try {
    return { content: [{ type: 'text', text: await inTurn(() => schema(readings, dialect)) }] }
  } catch (e) {
    return { content: [{ type: 'text', text: e.message }], isError: true }
  }
}

const body = request => new Promise((done, fail) => {
  const parts = []
  let size = 0
  request.on('data', part => {
    size += part.length
    if (size > MAX_BODY) fail(413)
    else parts.push(part)
  })
  request.on('end', () => done(Buffer.concat(parts).toString('utf8')))
  request.on('error', () => fail(400))
})

createServer(async (request, response) => {
  const reply = (status, value) => {
    if (status === 413) response.on('finish', () => request.destroy())
    response.writeHead(status, value === undefined ? {} : { 'Content-Type': 'application/json' })
    response.end(value === undefined ? undefined : JSON.stringify(value))
  }
  const { origin } = request.headers
  if (origin && !origins.includes(origin)) return reply(403)
  if (new URL(request.url, 'http://local').pathname !== '/mcp') return reply(404)
  if (request.method !== 'POST') return reply(405)
  let message
  try { message = JSON.parse(await body(request)) } catch (e) {
    return typeof e === 'number' ? reply(e)
      : reply(400, { jsonrpc: '2.0', id: null, error: { code: -32700, message: 'The body is not JSON' } })
  }
  if (!message || typeof message !== 'object' || Array.isArray(message) || typeof message.method !== 'string') {
    return reply(400, { jsonrpc: '2.0', id: null, error: { code: -32600, message: 'Not a request' } })
  }
  if (message.id === undefined) return reply(202)
  try {
    reply(200, { jsonrpc: '2.0', id: message.id, result: await answer(message.method, message.params) })
  } catch (e) {
    reply(200, { jsonrpc: '2.0', id: message.id, error: { code: e.code || -32603, message: e.message } })
  }
}).listen(port, host, function () { console.log(`http://${host}:${this.address().port}/mcp`) })
