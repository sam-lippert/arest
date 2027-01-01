//! The generated HTTP of one app, a peer of tools/js-runner/http.js: a path is a resource (verb:resource), POST
//! submit, navigate and panes are their verbs. The app owns the addresses, the offers and every write's verdict, and
//! lambda/base says which verb a request asks and what is answered. Only HTTP itself is read here. There are no event
//! streams: events/<path> is refused, and the viewer reads a resource again when it is asked to.
use crate::{a, app, defined, ev, q, wire, V};

const JSON: &str = "application/json; charset=utf-8";
const HTML: &str = "text/html; charset=utf-8";
const HEADERS: &str = "Vary: Accept\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n\
    Cross-Origin-Resource-Policy: same-origin\r\nContent-Security-Policy: default-src 'none'; connect-src 'self'; \
    style-src 'unsafe-inline'; script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'\r\n";

pub struct Request<'r> { pub method: &'r str, pub path: &'r str, pub accept: &'r str, pub kind: &'r str, pub body: &'r str }
pub struct Answer { pub status: u16, pub kind: &'static str, pub body: String }

fn json(status: u16, body: String) -> Answer { Answer { status, kind: JSON, body } }
pub fn error(status: u16) -> Answer { json(status, format!("{{\"status\":\"{}\"}}", status)) }

// ---- an answer --------------------------------------------------------------------------------------------------

fn list(v: &V) -> Option<&[V]> { match v { V::Q(x) => Some(x), _ => None } }
fn txt(v: &V) -> Option<&str> { match v { V::S(s) => Some(s), _ => None } }
fn written(v: &V) -> String { let mut o = String::new(); wire::write(v, &mut o); o }

// a resource's rows <name, value> as JSON's object of them
fn object(rows: &V) -> Result<String, String> {
    let mut o = String::from("{");
    for r in list(rows).ok_or("not a resource")? {
        let Some([k, v]) = list(r) else { return Err("not a resource".into()) };
        if o.len() > 1 { o.push(','); }
        wire::text(txt(k).ok_or("not a resource")?, &mut o);
        o.push(':');
        wire::write(v, &mut o);
    }
    o.push('}');
    Ok(o)
}

fn number(status: &V) -> Result<u16, String> { crate::show(status).parse().map_err(|_| "not a status".into()) }

// A path segment is not a form field: a literal + remains +, and %2F stays part of the identifier.
fn segment(raw: &str) -> Option<String> {
    let b = raw.as_bytes();
    let (mut o, mut i) = (Vec::with_capacity(b.len()), 0);
    while i < b.len() {
        let c = if b[i] == b'%' {
            let h = raw.get(i + 1..i + 3).filter(|h| h.bytes().all(|c| c.is_ascii_hexdigit()))?;
            i += 2;
            u8::from_str_radix(h, 16).ok()?
        } else { b[i] };
        if c < 32 || c == 127 { return None; }
        o.push(c);
        i += 1;
    }
    String::from_utf8(o).ok().filter(|s| !s.is_empty())
}

/// The browser's viewer, with its client in it.
fn viewer() -> String {
    include_str!("../../java-runner/browser.html").replace("/* AREST_RESOURCE_CLIENT */", include_str!("../../java-runner/resource-client.mjs"))
}

// Which verb a request asks, the shape its body must have and what is answered are lambda/base's (http:asked and
// http:answered), the same in every host.
fn answered(p: &Request, db: &str, caller: &str) -> Result<Answer, String> {
    if p.path == "events" || p.path.starts_with("events/") { return Ok(error(404)); }
    let mut path = Vec::new();
    if !p.path.is_empty() {
        for s in p.path.split('/') { match segment(s) { Some(s) => path.push(a(&s)), None => return Ok(error(400)) } }
    }
    // what is no JSON has none of the shapes
    let body = if p.method == "POST" { wire::parse(p.body).unwrap_or_else(|_| a("")) } else { a("") };
    let asked = ev(&a("http:asked"), &q(vec![a(p.method), q(path), a(p.kind), body]))?;
    let (verb, args, absent) = match list(&asked) {
        Some([status]) => return Ok(error(number(status)?)),
        Some([verb, args, _, absent]) => (format!("verb:{}", crate::show(verb)), args, absent),
        _ => return Err("not a request".into()),
    };
    if !defined(&verb) { return Ok(error(number(absent)?)); }
    let out = app::invoke(db, &verb, caller, args.clone())?;
    let said = ev(&a("http:answered"), &q(vec![a(db), a(caller), a(p.accept), asked.clone(), out]))?;
    let Some([status, kind, value]) = list(&said) else { return Err("not an answer".into()) };
    let status = number(status)?;
    Ok(match txt(kind) {
        Some("page") => Answer { status, kind: HTML, body: viewer() },
        Some("object") => json(status, object(value)?),
        _ => json(status, written(value)),
    })
}

pub fn answer(p: &Request, db: &str, caller: &str) -> Answer {
    answered(p, db, caller).unwrap_or_else(|e| {
        // the caller is told no more than that; the operator reads why
        eprintln!("host: {} /{}: {}", p.method, p.path, e.chars().take(600).collect::<String>());
        error(500)
    })
}

/// The whole response to one request, read as request.rs frames it: its head (the request line and the headers) and
/// its body. port is the loopback port of a trusted local session, which alone may ask; None serves any host by name.
pub fn respond(framed: Result<(&[u8], &[u8]), u16>, db: &str, caller: &str, port: Option<u16>) -> Vec<u8> {
    let mut allow = "";
    let r = framed.map(|(head, body)| {
        let head = String::from_utf8_lossy(head);
        let mut lines = head.split("\r\n");
        let mut first = lines.next().unwrap_or("").split(' ');
        let (method, target) = (first.next().unwrap_or(""), first.next().unwrap_or("").split('?').next().unwrap_or(""));
        let named: Vec<(&str, &str)> = lines.filter_map(|l| l.split_once(':')).map(|(k, v)| (k.trim(), v.trim())).collect();
        let all = |n: &str| named.iter().filter(|(k, _)| k.eq_ignore_ascii_case(n)).map(|(_, v)| *v).collect::<Vec<_>>();
        let one = |n: &str| all(n).first().copied().unwrap_or("");
        if matches!(target, "/navigate" | "/submit" | "/panes") { allow = "Allow: GET, POST\r\n"; } else { allow = "Allow: GET\r\n"; }
        // a loopback binding alone lets a browser send requests on behalf of an unrelated site
        let hosts = all("host");
        let here = format!("http://{}", one("host")).to_ascii_lowercase();
        let local = |p: u16| ["localhost", "127.0.0.1", "[::1]"].iter().any(|h| here == format!("http://{}:{}", h, p) || here == format!("http://{}", h));
        let (site, origins, from) = (one("sec-fetch-site"), all("origin"), one("referer").to_ascii_lowercase());
        if hosts.len() != 1 || !port.is_none_or(local) || !matches!(site, "" | "same-origin" | "none")
            || origins.len() > 1 || origins.first().is_some_and(|o| o.to_ascii_lowercase() != here)
            || !(from.is_empty() || from.starts_with(&format!("{}/", here))) { return error(403); }
        if !target.starts_with('/') || target.starts_with("//") { return error(400); }
        let Ok(body) = std::str::from_utf8(body) else { return error(400) };
        answer(&Request { method, path: &target[1..], accept: one("accept"), kind: one("content-type"), body }, db, caller)
    }).unwrap_or_else(error);
    let mut out = format!("HTTP/1.1 {} {}\r\n{}{}Content-Type: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", r.status,
        if r.status < 400 { "OK" } else { "Error" }, HEADERS, if r.status == 405 { allow } else { "" }, r.kind, r.body.len()).into_bytes();
    out.extend_from_slice(r.body.as_bytes());
    out
}
