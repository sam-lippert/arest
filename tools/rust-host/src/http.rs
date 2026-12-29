//! The generated HTTP of one app, a peer of tools/js-runner/http.js: a path is a resource (verb:resource), POST
//! submit, navigate and panes are their verbs. The app owns the addresses, the offers and every write's verdict. Only
//! the shape of a body is checked here. There are no event streams: events/<path> is refused, and the viewer reads a
//! resource again when it is asked to.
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

// ---- the shapes of a body, each value as wire.rs reads it ------------------------------------------------------

fn list(v: &V) -> Option<&[V]> { match v { V::Q(x) => Some(x), _ => None } }
fn txt(v: &V) -> Option<&str> { match v { V::S(s) => Some(s), _ => None } }
fn word(v: &V) -> bool { txt(v).is_some_and(|s| !s.trim().is_empty()) }
fn flag(v: &V) -> bool { matches!(txt(v), Some("T" | "F")) }
fn empty(v: &V) -> bool { list(v).is_some_and(|x| x.is_empty()) }
fn all(v: &V, f: impl Fn(&V) -> bool) -> bool { list(v).is_some_and(|x| x.iter().all(f)) }
fn pair(v: &V, f: impl Fn(&V, &V) -> bool) -> bool { matches!(list(v), Some([x, y]) if f(x, y)) }
fn pairs(v: &V, blank: bool) -> bool { all(v, |f| pair(f, |k, x| word(k) && txt(x).is_some() && (blank || word(x)))) }

// <collection, id, transition, fields> or <path, operation, witness, fields>
fn submission(v: &V) -> bool {
    let Some([to, op, third, fields]) = list(v) else { return false };
    word(op) && if list(to).is_some() { !empty(to) && all(to, word) && pairs(third, true) && pairs(fields, true) }
        else { word(to) && word(third) && pairs(fields, false) }
}

fn width(v: &V) -> bool {
    txt(v).is_some_and(|s| s.len() <= 5 && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit()) && s.parse::<u32>().is_ok_and(|n| n <= 65535))
}

// <stacks, address, widths, registered, defaults, from>, and the app where the frame names one
fn frame(p: &[V]) -> bool {
    (p.len() == 6 || p.len() == 7) && p[..5].iter().all(|v| list(v).is_some()) && p[5..].iter().all(|v| txt(v).is_some() || empty(v))
        && list(&p[2]).is_some_and(|w| w.len() == 1 || w.len() == 2) && all(&p[2], |w| pair(w, |n, x| txt(n).is_some_and(|s| !s.is_empty()) && width(x)))
        && all(&p[3], |n| txt(n).is_some())
        // a link back to the root carries the empty address inside the link
        && (matches!(list(&p[1]), Some([only]) if empty(only)) || all(&p[1], |s| txt(s).is_some_and(|s| !s.is_empty())))
}

fn pane_key(v: &V) -> bool { pair(v, |k, x| txt(k) == Some("master") && txt(x).is_some() || matches!(txt(k), Some("detail" | "popover")) && txt(x) == Some("")) }
fn entry(v: &V) -> bool { matches!(list(v), Some([k, path, own]) if word(k) && all(path, word) && flag(own)) }
fn panes(v: &V) -> bool {
    let Some([tab, slots, op, to, key, e, own, vetoes]) = list(v) else { return false };
    let distinct = |s: &[V]| (0..s.len()).all(|i| (0..i).all(|j| !crate::deep_eq(&list(&s[i]).unwrap()[0], &list(&s[j]).unwrap()[0])));
    txt(tab).is_some() && word(op) && txt(to).is_some() && txt(key).is_some() && (entry(e) || empty(e) && txt(op) != Some("show")) && flag(own)
        && all(slots, |s| pair(s, |k, es| pane_key(k) && all(es, entry))) && list(slots).is_some_and(distinct)
        && all(vetoes, |v| pair(v, |k, e| pane_key(k) && entry(e)))
}

// ---- an answer --------------------------------------------------------------------------------------------------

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

fn status(rows: &V) -> u16 { wire::member(rows, "status").and_then(|s| crate::show(&s).parse().ok()).unwrap_or(500) }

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

fn submit(p: &Request, db: &str, caller: &str, args: &V, native: Option<Vec<V>>) -> Result<Answer, String> {
    if !defined("verb:submit") { return Ok(error(405)); }
    if !p.kind.split(';').next().unwrap_or("").trim().eq_ignore_ascii_case("application/json") { return Ok(error(415)); }
    if !submission(args) { return Ok(error(400)); }
    let out = app::invoke(db, "verb:submit", caller, args.clone())?;
    let code = status(&out);
    if ![200, 409, 422].contains(&code) { return Ok(error(500)); }
    let Some(mut native) = native else { return Ok(json(code, object(&out)?)) };
    // the verdict is an operand of its own, and only a completed submission supplies it
    let said = |n: &str| wire::member(&out, n).unwrap_or_else(|| q(vec![]));
    let args = list(args).unwrap();
    let receipt = if list(&args[0]).is_some() {
        native[1] = said("path");
        q(vec![said("outcome"), args[1].clone(), said("details"), a("crud"), args[2].clone()])
    } else { q(vec![said("outcome"), args[2].clone(), said("details")]) };
    Ok(json(code, written(&ev(&a("verb:navigate"), &q(vec![a(db), a(caller), q(native), receipt, out.clone()]))?)))
}

// A native submit is a tagged link and then the field pairs. An ordinary path, even one starting with submit, is a read.
fn navigate(p: &Request, db: &str, caller: &str, body: &V) -> Result<Answer, String> {
    if !defined("verb:navigate") { return Ok(error(404)); }
    let Some(parts) = list(body).filter(|b| b.len() >= 2) else { return Ok(error(400)) };
    let Some(path) = list(&parts[1]) else { return Ok(error(400)) };
    if let Some([tag, to, id, op]) = path.first().and_then(list) {
        if txt(tag) == Some("submit") {
            let mut request = parts.to_vec();
            request[1] = if list(to).is_some() { to.clone() } else { q(vec![to.clone(), id.clone()]) };
            if !frame(&request) { return Ok(error(400)); }
            return submit(p, db, caller, &q(vec![to.clone(), id.clone(), op.clone(), q(path[1..].to_vec())]), Some(request));
        }
    }
    if !frame(parts) { return Ok(error(400)); }
    Ok(json(200, written(&ev(&a("verb:navigate"), &q(vec![a(db), a(caller), body.clone()]))?)))
}

fn wants_html(accept: &str) -> bool {
    accept.split(',').any(|t| {
        let mut f = t.split(';').map(str::trim);
        let zero = |f: &str| f.get(..2).is_some_and(|q| q.eq_ignore_ascii_case("q=")) && f[2..].parse::<f32>().is_ok_and(|n| n == 0.0);
        f.next().is_some_and(|k| k.eq_ignore_ascii_case("text/html")) && !f.any(zero)
    })
}

/// The browser's viewer, with its client in it.
fn viewer() -> String {
    include_str!("../../java-runner/browser.html").replace("/* AREST_RESOURCE_CLIENT */", include_str!("../../java-runner/resource-client.mjs"))
}

fn answered(p: &Request, db: &str, caller: &str) -> Result<Answer, String> {
    if p.method == "POST" {
        let body = wire::parse(p.body).unwrap_or_else(|_| a(""));
        return match p.path {
            "submit" => submit(p, db, caller, &body, None),
            "navigate" => navigate(p, db, caller, &body),
            "panes" if !defined("verb:panes") => Ok(error(404)),
            "panes" if !panes(&body) => Ok(error(400)),
            "panes" => Ok(json(200, written(&ev(&a("verb:panes"), &q(vec![a(db), a(caller), body]))?))),
            _ => Ok(error(405)),
        };
    }
    if p.method != "GET" { return Ok(error(405)); }
    if !defined("verb:resource") || p.path == "events" || p.path.starts_with("events/") { return Ok(error(404)); }
    let mut path = Vec::new();
    if !p.path.is_empty() {
        for s in p.path.split('/') { match segment(s) { Some(s) => path.push(a(&s)), None => return Ok(error(400)) } }
    }
    let out = app::invoke(db, "verb:resource", caller, q(vec![q(path)]))?;
    let code = status(&out);
    if !(200..=599).contains(&code) { return Ok(error(500)); }
    // What may not be read, or is not there, is a page too: it says so, and a person can sign in on it.
    if [200, 401, 403, 404].contains(&code) && wants_html(p.accept) { return Ok(Answer { status: code, kind: HTML, body: viewer() }); }
    Ok(json(code, object(&out)?))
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
