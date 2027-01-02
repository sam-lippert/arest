// ONE APP SERVED BY THE CORE, a peer of tools/java-runner/Host.java, tools/js-runner/host.js and
// tools/cs-runner/host/Host.cs. JSON-RPC on stdio, one message to a line, and every answer is a DEF the census wrote
// for the app (tools/lean-host, Core.Serve): app:tools for the tools listed, verb:<name> for a call, over <database,
// caller, arguments>. The store directory holds those DEFs (app.lam) and the database (store.db), both
// written by tools/java-runner/Compile.java. The core reads lambda/base, the driver of the store and the app's DEFs, and no
// other lambda.
//
//   arest-serve <store directory>                        serve MCP on stdio
//   arest-serve <store directory> --call <tool> <json>   one call, answered on stdout
//   arest-serve <store directory> --http <port>          the generated HTTP on loopback (http.rs), 0 for a free port
//
// AREST_BASE names lambda/base, by default where it stands in this repository, and AREST_DRIVER the driver of the store,
// by default the file sqlite beside it. The caller is this process's login, AREST_LOGIN; a login by credential (AREST_LOGIN_URL) is the Java host's, and this one does not start with one. A
// call (--call) the verb does not answer exits 1.
use arest_host::{a, app, at, ev, http, q, request, seq, show, wire, V};
use std::io::{BufRead, Write};
use std::time::Instant;

fn var(k: &str) -> String { std::env::var(k).unwrap_or_default() }

fn slash(p: &str) -> Result<String, String> {
    let full = std::fs::canonicalize(p).map_err(|e| format!("{}: {}", p, e))?;
    Ok(full.to_string_lossy().trim_start_matches(r"\\?\").replace('\\', "/"))
}

// The DEFs of the app in a store directory. A cell of a store holds a whole store, in cells/<name> of its directory, and
// has the program of the one it is in until one of its own is compiled into it.
fn program(dir: &str) -> String {
    let mut at = dir.to_string();
    loop {
        let own = format!("{}/app.lam", at);
        if std::path::Path::new(&own).exists() { return own; }
        match at.rsplit_once('/').and_then(|(cells, _)| cells.strip_suffix("/cells")) {
            Some(up) => at = up.to_string(),
            None => return format!("{}/app.lam", dir),
        }
    }
}

// SQLite's driver stands beside lambda/base
fn beside(base: &str) -> String { std::path::Path::new(base).with_file_name("sqlite").to_string_lossy().into_owned() }

fn boot(dir: &str) -> Result<String, String> {
    if !var("AREST_LOGIN_URL").is_empty() { return Err("host: a login by credential is the Java host's".into()); }
    let db = format!("{}/store.db", dir);
    if !std::path::Path::new(&db).exists() { return Err(format!("host: {} has no store.db; the Java host's Compile writes one", dir)); }
    let named = var("AREST_BASE");
    let base = slash(if named.is_empty() { concat!(env!("CARGO_MANIFEST_DIR"), "/../../lambda/base") } else { &named })?;
    let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("lambda reader: cannot read {}: {}", p, e));
    let named = var("AREST_DRIVER");
    let driver = slash(&if named.is_empty() { beside(&base) } else { named })?;
    app::boot(&base, &read(&base)?, &read(&driver)?, &read(&program(dir))?)?;
    Ok(db)
}

fn written(v: &V) -> String { let mut o = String::new(); wire::write(v, &mut o); o }

fn say(name: &str, operands: &[&str]) -> String {
    ev(&a(name), &q(operands.iter().map(|s| a(s)).collect())).map(|v| written(&v)).unwrap_or_else(|e| e)
}

// a call of a verb: the JSON text of its answer, or what went wrong, and whether it went wrong
fn call(db: &str, name: &str, given: &V, caller: &str) -> (String, bool) {
    let mut argv = wire::member(given, "args").unwrap_or_else(|| given.clone());
    if !matches!(argv, V::Q(_)) { argv = q(vec![argv]); }
    match app::invoke(db, &format!("verb:{}", name), caller, argv) {
        Ok(v) => (written(&v), false),
        Err(e) => (say("route:unanswered", &[name, &e]), true),
    }
}

fn json(s: &str) -> String { let mut o = String::new(); wire::text(s, &mut o); o }

// the JSON a message gives its id, as it was sent
fn id_of(line: &str, msg: &V) -> String {
    match wire::member(msg, "id") {
        Some(V::S(s)) if line.replace(' ', "").contains(&format!("\"id\":{}", s)) => s.to_string(),
        Some(V::S(s)) => json(&s),
        _ => "null".into(),
    }
}

fn handle(db: &str, line: &str) -> Result<Option<String>, String> {
    let msg = wire::parse(line)?;
    let id = id_of(line, &msg);
    let word = |v: Option<V>| v.map(|v| show(&v)).unwrap_or_default();
    let method = word(wire::member(&msg, "method"));
    let reply = |r: String| Ok(Some(format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{}}}", id, r)));
    let caller = var("AREST_LOGIN");
    match method.as_str() {
        "initialize" => reply("{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"arest\",\"version\":\"1.0.0\"}}".into()),
        "tools/list" => {
            let mut tools = Vec::new();
            for r in seq(&ev(&a("app:tools"), &a(db))?)?.iter() {
                tools.push(format!("{{\"name\":{},\"description\":{},\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"args\":{{\"type\":\"array\"}}}}}}}}",
                    json(&show(&at(r, 0)?)), json(&show(&at(r, 1)?))));
            }
            reply(format!("{{\"tools\":[{}]}}", tools.join(",")))
        }
        "tools/call" => {
            let p = wire::member(&msg, "params").unwrap_or_else(|| q(vec![]));
            let given = wire::member(&p, "arguments").unwrap_or_else(|| q(vec![]));
            let (text, wrong) = call(db, &word(wire::member(&p, "name")), &given, &caller);
            reply(format!("{{\"content\":[{{\"type\":\"text\",\"text\":{}}}],\"isError\":{}}}", json(&text), wrong))
        }
        _ if id == "null" => Ok(None),
        _ => Ok(Some(fail(&id, &say("route:unknown_method", &[&method])))),
    }
}

fn fail(id: &str, message: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"error\":{{\"code\":-32603,\"message\":{}}}}}", id, json(message))
}

// one request at a time, one to a connection
fn listen(db: &str, port: u16) -> Result<(), String> {
    use std::io::Read;
    let at = std::net::TcpListener::bind(("127.0.0.1", port)).map_err(|e| e.to_string())?;
    let port = at.local_addr().map_err(|e| e.to_string())?.port();
    eprintln!("host: HTTP on 127.0.0.1:{}", port);
    for peer in at.incoming() {
        let Ok(mut peer) = peer else { continue };
        let _ = peer.set_read_timeout(Some(std::time::Duration::from_secs(10)));
        let (mut framed, mut buf) = (request::Framed::new(), [0u8; 16384]);
        while let Ok(n) = peer.read(&mut buf) {
            if n == 0 { break; }
            framed.receive(&buf[..n]);
            if let Some(r) = framed.claim(true) {
                let out = http::respond(r, db, &var("AREST_LOGIN"), Some(port));
                let _ = peer.write_all(&out).and_then(|_| peer.shutdown(std::net::Shutdown::Write));
                // what is still coming is read, or closing would take the answer back
                while matches!(peer.read(&mut buf), Ok(n) if n > 0) {}
                break;
            }
        }
    }
    Ok(())
}

fn run() -> Result<i32, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let dir = slash(args.first().ok_or("arest-serve <store directory>")?)?;
    let t = Instant::now();
    let db = boot(&dir)?;
    eprintln!("host: {} loaded in {} ms", dir, t.elapsed().as_millis());
    if args.len() > 2 && args[1] == "--http" {
        listen(&db, args[2].parse().map_err(|_| "a port")?)?;
        return Ok(0);
    }
    let mut out = std::io::stdout().lock();
    if args.len() > 2 && args[1] == "--call" {
        let given = wire::parse(args.get(3).map(|s| s.as_str()).unwrap_or("[]"))?;
        let t = Instant::now();
        let (text, wrong) = call(&db, &args[2], &given, &var("AREST_LOGIN"));
        eprintln!("host: {} answered in {} ms", args[2], t.elapsed().as_millis());
        writeln!(out, "{}", text).map_err(|e| e.to_string())?;
        return Ok(wrong as i32);
    }
    for line in std::io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() { continue; }
        if let Some(r) = handle(&db, &line).unwrap_or_else(|e| Some(fail("null", &e))) {
            writeln!(out, "{}", r).and_then(|_| out.flush()).map_err(|e| e.to_string())?;
        }
    }
    Ok(0)
}

fn main() {
    std::process::exit(arest_host::deep(|| run().unwrap_or_else(|e| { eprintln!("{}", e); 2 })));
}
