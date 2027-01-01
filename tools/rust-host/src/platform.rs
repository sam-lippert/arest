// The platform's registrations on a native host, a peer of tools/java-runner/Registrations.java,
// tools/js-runner/registrations.js and tools/cs-runner/Registrations.cs, written from the JS host's line for
// line: one body for each Function metamodel/resolution.md declares with Definition Origin 'registered' and
// lambda applies. Each is outside D (a clock, a file, entropy, a database engine), which is why it is
// registered and not defined (AREST.tex Def. 9); a body that decides more than its row says is meaning in
// the host.
//
// A write call is one transaction: it commits whole or leaves the database as it was (Backus 14.3.1). SQLite
// is the bundled one rusqlite builds, pinned near the Java host's sqlite-jdbc, so the hosts answer from the
// same engine; every value is answered as the text SQLite gives it and NULL as #.
use crate::{a, at, clock, ev, q, register, round, seq, show, text, V, R};
use rusqlite::{types::ValueRef, Connection, OpenFlags};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

const KEY: &str = "AREST_MASTER_KEY";

fn present(s: &Option<String>) -> bool { matches!(s, Some(v) if !v.is_empty()) }

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

fn sha256(b: &[u8]) -> Vec<u8> { use sha2::Digest; sha2::Sha256::digest(b).to_vec() }

fn err<E: std::fmt::Display>(e: E) -> String { e.to_string() }

// The master key: the AREST_MASTER_KEY line of the .env in the app's own package (app:package), else the environment's,
// else that line of the .env beside the lambda. Never printed.
fn master_key(root: &str) -> Option<String> {
    let package = if crate::defined("app:package") { ev(&a("app:package"), &q(vec![])).and_then(|p| text(&p)).ok() } else { None };
    package.and_then(|p| key_in(&p)).or_else(|| std::env::var(KEY).ok().filter(|v| !v.is_empty())).or_else(|| key_in(root))
}

fn key_in(dir: &str) -> Option<String> {
    let p = std::path::Path::new(dir).join(".env");
    let t = std::fs::read_to_string(p).ok()?;
    for line in t.lines() {
        let l = line.trim_start();
        if let Some(rest) = l.strip_prefix(KEY) {
            let rest = rest.trim_start();
            if let Some(v) = rest.strip_prefix('=') {
                let mut v = v.trim().to_string();
                if v.len() > 1 && ((v.starts_with('"') && v.ends_with('"')) || (v.starts_with('\'') && v.ends_with('\''))) { v = v[1..v.len() - 1].to_string(); }
                return if v.is_empty() { None } else { Some(v) };
            }
        }
    }
    None
}

fn random(n: usize) -> Result<Vec<u8>, String> { let mut b = vec![0u8; n]; getrandom::getrandom(&mut b).map_err(err)?; Ok(b) }

fn b64e(b: &[u8]) -> String { use base64::Engine; base64::engine::general_purpose::STANDARD.encode(b) }
fn b64d(s: &str) -> Result<Vec<u8>, String> { use base64::Engine; base64::engine::general_purpose::STANDARD.decode(s).map_err(err) }

#[cfg(not(target_os = "uefi"))]
fn verify(x: &V) -> R {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
    use ring::signature::{RsaPublicKeyComponents, UnparsedPublicKey};
    use ring::signature::{ECDSA_P256_SHA256_FIXED, RSA_PKCS1_2048_8192_SHA256};
    let (algorithm, key) = (text(&at(x, 0)?)?, text(&at(x, 1)?)?);
    let (signed, signature) = (text(&at(x, 2)?)?, text(&at(x, 3)?)?);
    let rsa = &*algorithm == "RS256";
    if !rsa && &*algorithm != "ES256" {
        return Err(format!("crypt:verify: this host knows no algorithm {}", algorithm));
    }
    let valid = || -> Option<()> {
        let key = crate::wire::parse(&key).ok()?;
        let member = |name: &str| crate::wire::member(&key, name).and_then(|v| text(&v).ok());
        let is = |name: &str, value: &str| member(name).filter(|v| &**v == value).map(|_| ());
        let octets = |name: &str| URL_SAFE_NO_PAD.decode(member(name)?.as_bytes()).ok();
        let signature = URL_SAFE_NO_PAD.decode(signature.as_bytes()).ok()?;
        if rsa {
            is("kty", "RSA")?;
            let key = RsaPublicKeyComponents { n: octets("n")?, e: octets("e")? };
            key.verify(&RSA_PKCS1_2048_8192_SHA256, signed.as_bytes(), &signature).ok()
        } else {
            is("kty", "EC")?;
            is("crv", "P-256")?;
            let coordinate = |name: &str| octets(name).filter(|b| b.len() == 32);
            let point = [vec![4], coordinate("x")?, coordinate("y")?].concat();
            UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, point).verify(signed.as_bytes(), &signature).ok()
        }
    };
    Ok(a(if valid().is_some() { "T" } else { "F" }))
}

// AES-256-GCM under the SHA-256 of the key's text, one text atom: base64 of iv (12) || tag (16) || ciphertext, the iv
// drawn from the key and the text, so one text is one ciphertext
fn encrypt(x: &V) -> R {
    sealed(&text(&at(x, 0)?)?, text(&at(x, 1)?)?.as_bytes())
}

fn sealed(key: &str, plain: &[u8]) -> R {
    use aes_gcm::{aead::Aead, Aes256Gcm, KeyInit, Nonce};
    use hmac::Mac;
    let mut mac = <hmac::Hmac<sha2::Sha256> as Mac>::new_from_slice(&sha256(format!("iv {}", key).as_bytes())).map_err(err)?;
    mac.update(plain);
    let iv = mac.finalize().into_bytes()[..12].to_vec();
    let c = Aes256Gcm::new_from_slice(&sha256(key.as_bytes())).map_err(err)?;
    let out = c.encrypt(Nonce::from_slice(&iv), plain).map_err(err)?;
    let (ct, tag) = out.split_at(out.len() - 16);
    let mut all = iv.clone();
    all.extend_from_slice(tag);
    all.extend_from_slice(ct);
    Ok(a(&b64e(&all)))
}

fn decrypt(x: &V) -> R {
    use aes_gcm::{aead::Aead, Aes256Gcm, KeyInit, Nonce};
    let all = b64d(&text(&at(x, 1)?)?)?;
    if all.len() < 28 { return Err("crypt:decrypt on a ciphertext shorter than its iv and tag".into()); }
    let c = Aes256Gcm::new_from_slice(&sha256(text(&at(x, 0)?)?.as_bytes())).map_err(err)?;
    let mut body = all[28..].to_vec();
    body.extend_from_slice(&all[12..28]);
    let p = c.decrypt(Nonce::from_slice(&all[..12]), body.as_ref()).map_err(|e| format!("crypt:decrypt: {}", e))?;
    Ok(a(&String::from_utf8_lossy(&p)))
}

fn genkey(x: &V) -> R {
    let p = text(x)?;
    if present(&std::env::var(KEY).ok()) { return Err(format!("crypt:genkey refuses: {} is already set in the environment", KEY)); }
    let had = std::fs::read_to_string(&p).unwrap_or_default();
    if had.lines().any(|l| { let t = l.trim_start(); t.strip_prefix(KEY).map(|r| r.trim_start().starts_with('=')).unwrap_or(false) }) {
        return Err(format!("crypt:genkey refuses: {} is already in {}", KEY, p));
    }
    let key = b64e(&random(32)?);
    let mut add = String::new();
    if !(had.is_empty() || had.ends_with('\n')) { add.push('\n'); }
    add.push_str(&format!("{}={}\n", KEY, key));
    use std::io::Write;
    std::fs::OpenOptions::new().create(true).append(true).open(&p).and_then(|mut f| f.write_all(add.as_bytes())).map_err(err)?;
    Ok(a(&hex(&sha256(key.as_bytes()))[..12]))
}

// <path, offset, length> -> ciphertext: the value a package's .env holds at that place, sealed under this host's key.
fn env_seal(x: &V, key: Option<String>) -> R {
    let p = text(&at(x, 0)?)?;
    let place = |i| text(&at(x, i)?)?.parse::<usize>().map_err(err);
    let (off, len) = (place(1)?, place(2)?);
    if std::path::Path::new(&p).file_name() != Some(".env".as_ref()) { return Err(format!("env:seal reads a file named .env and no other: {}", p)); }
    let all = std::fs::read(&p).map_err(err)?;
    if off < 1 || off.saturating_add(len) >= all.len() || all[off - 1] != b'\'' || all[off + len] != b'\'' {
        return Err(format!("env:seal: {} is not as it was compiled from; compile the app again", p));
    }
    let key = key.ok_or_else(|| format!("env:seal: there is no {} to store a value of {} through crypt:encrypt", KEY, p))?;
    sealed(&key, String::from_utf8_lossy(&all[off..off + len]).replace("''", "'").as_bytes())
}

// ---- fetch -------------------------------------------------------------------------------------------

// a value as a form writes it, as java.net.URLEncoder does
fn formed(v: &str) -> String {
    v.bytes().map(|b| match b {
        b' ' => "+".into(),
        b if b.is_ascii_alphanumeric() || b"*-._".contains(&b) => (b as char).to_string(),
        b => format!("%{:02X}", b),
    }).collect()
}

#[cfg_attr(target_os = "uefi", allow(dead_code))]
struct Sent { method: String, url: String, headers: Vec<(String, String)>, body: String, opened: Vec<String>, held: String }

// <request, credential> as what is sent, or why it is not. A null is read as the empty sequence, as wire.rs reads it.
fn request(x: &V, key: Option<String>, url: &mut String) -> Result<Sent, String> {
    use crate::wire;
    let not = |why: String| Err(format!("not sent: {}", why));
    let req = wire::parse(&text(&at(x, 0)?)?).map_err(|_| "not sent: the request is not JSON")?;
    if !matches!(req, V::Q(_)) { return not("the request is not a JSON object".into()); }
    let said = |v: Option<V>| v.filter(|v| !matches!(v, V::Q(_))).map(|v| show(&v));
    let rows = |name: &str| -> Vec<(String, Option<String>)> {
        let Some(V::Q(rows)) = wire::member(&req, name) else { return Vec::new() };
        rows.iter().filter_map(|r| Some((show(&at(r, 0).ok()?), said(at(r, 1).ok())))).collect()
    };
    let address = said(wire::member(&req, "address")).unwrap_or_default();
    let query: Vec<String> = rows("params").into_iter().filter_map(|(n, v)| Some(format!("{}={}", formed(&n), formed(&v?)))).collect();
    *url = format!("{}{}{}", address, if query.is_empty() { "" } else if address.contains('?') { "&" } else { "?" }, query.join("&"));
    let mut headers: Vec<(String, String)> = rows("headers").into_iter().map(|(n, v)| (n, v.unwrap_or_default())).collect();
    let cred: Vec<String> = seq(&at(x, 1)?)?.iter().map(show).collect();
    let (mut opened, mut held) = (Vec::new(), String::new());
    if let [name, encoding, sealed, ..] = cred.as_slice() {
        if !sealed.is_empty() && sealed != "#" {
            let Some(key) = key else { return not(format!("this host holds no {} to open the connection's Secret Reference", KEY)) };
            let Ok(plain) = decrypt(&q(vec![a(&key), a(sealed)])) else {
                return not(format!("the connection's Secret Reference does not open under this host's {}", KEY));
            };
            let secret = text(&plain)?.to_string();
            let plain = match encoding.as_str() {
                "base64" => b64e(text(&plain)?.as_bytes()),
                "" | "#" => text(&plain)?.to_string(),
                other => return not(format!("the credential encoding the connection declares, {}, is not one written", other)),
            };
            let mut put = false;
            for (n, v) in &mut headers {
                if n.eq_ignore_ascii_case(name) { *v = if v.is_empty() { plain.clone() } else { format!("{} {}", v, plain) }; put = true; }
            }
            if !put { headers.push((name.clone(), plain.clone())); }
            opened = [plain, secret].into_iter().filter(|o| !o.is_empty()).collect();
            held = sealed.clone();
        }
    }
    let body = said(wire::member(&req, "body")).unwrap_or_default();
    if !body.is_empty() && !headers.iter().any(|(n, _)| n.eq_ignore_ascii_case("content-type")) {
        headers.push(("Content-Type".into(), "text/plain;charset=UTF-8".into()));
    }
    // what refuses a header may quote its value, which may be the credential
    if headers.iter().any(|(_, v)| v.bytes().any(|b| b < 32 && b != 9 || b == 127)) { return not("invalid HTTP request".into()); }
    Ok(Sent { method: said(wire::member(&req, "method")).unwrap_or_else(|| "GET".into()), url: url.clone(), headers, body, opened, held })
}

#[cfg(target_os = "uefi")]
fn send(_: Sent) -> Result<(u16, String), String> { Err("not sent: this firmware host has no client for HTTP".into()) }

#[cfg(not(target_os = "uefi"))]
fn send(r: Sent) -> Result<(u16, String), String> {
    use std::{io::Read, time::Duration};
    thread_local!(static AGENT: ureq::Agent = ureq::AgentBuilder::new().redirects(0)
        .timeout_connect(Duration::from_secs(15)).timeout(Duration::from_secs(120)).build());
    let mut request = AGENT.with(|c| c.request(&r.method, &r.url));
    for (n, v) in &r.headers { request = request.set(n, v); }
    let reply = match if r.body.is_empty() { request.call() } else { request.send_bytes(r.body.as_bytes()) } {
        Ok(reply) | Err(ureq::Error::Status(_, reply)) => reply,
        Err(ureq::Error::Transport(e)) => return Err(match e.kind() {
            ureq::ErrorKind::BadHeader | ureq::ErrorKind::InvalidUrl | ureq::ErrorKind::UnknownScheme => "not sent: invalid HTTP request".into(),
            kind @ (ureq::ErrorKind::Dns | ureq::ErrorKind::ConnectionFailed) => format!("not reached: {}: {}", kind, e.message().unwrap_or("")),
            kind => format!("{}: {}", kind, e.message().unwrap_or("")),
        }),
    };
    let (status, mut bytes) = (reply.status(), Vec::new());
    reply.into_reader().read_to_end(&mut bytes).map_err(err)?;
    Ok((status, String::from_utf8_lossy(&bytes).into_owned()))
}

// <request, credential, wait> -> <status, text, address>: a request the core wrote, a JSON object, sent once with no
// redirect followed, after so many milliseconds where a wait is given; the credential <header, encoding, the
// connection's Secret Reference as the store holds it>, or none. The reference is opened here and nowhere else. Where
// no answer came the status is 0 and the text says why: "not sent: " where this host cannot send the request, "not
// reached: " where no connection was made, else it may have arrived. Nothing answered quotes the credential: where a
// reply does, it says the reference the store holds.
fn fetch(x: &V, key: Option<String>) -> R {
    let mut url = String::new();
    let (status, said) = request(x, key, &mut url).and_then(|r| {
        if let Some(wait) = seq(x)?.get(2) { std::thread::sleep(std::time::Duration::from_millis(show(wait).parse().map_err(err)?)); }
        let (opened, held) = (r.opened.clone(), r.held.clone());
        let (status, said) = send(r)?;
        Ok((status, opened.iter().fold(said, |said, o| said.replace(o, &held))))
    }).unwrap_or_else(|why| (0, why));
    Ok(q(vec![a(&status.to_string()), a(&said), a(&url)]))
}

// ---- sqlite ------------------------------------------------------------------------------------------

fn open(p: &str, read_only: bool) -> Result<Connection, String> {
    let flags = if read_only { OpenFlags::SQLITE_OPEN_READ_ONLY } else { OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE };
    let db = Connection::open_with_flags(p, flags | OpenFlags::SQLITE_OPEN_NO_MUTEX | OpenFlags::SQLITE_OPEN_URI).map_err(|e| format!("sqlite: cannot open {}: {}", p, e))?;
    // another process can be writing to the same store: a statement waits that long for it, on every host alike
    db.busy_timeout(std::time::Duration::from_secs(30)).map_err(err)?;
    Ok(db)
}

// SQLite's %!.15g: fifteen digits, with an exponent where it is below -4 or the digits run out before the point
fn real_text(v: f64) -> String {
    if v.is_nan() { return "NaN".into(); }
    if v.is_infinite() { return if v > 0.0 { "Inf".into() } else { "-Inf".into() }; }
    let s = if v == 0.0 { "0.00000000000000".to_string() } else {
        let e = format!("{:.14e}", v);                       // d.ddddddddddddddeX
        let (m, x) = e.split_at(e.find('e').unwrap());
        let exp: i32 = x[1..].parse().unwrap_or(0);
        let neg = m.starts_with('-');
        let digits: String = m.chars().filter(|c| c.is_ascii_digit()).collect();
        let body = if !(-4..15).contains(&exp) {
            format!("{}.{}e{}{}", &digits[..1], &digits[1..], if exp < 0 { "-" } else { "+" }, exp.abs())
        } else if exp >= 0 {
            let k = (exp + 1) as usize;
            if k < 15 { format!("{}.{}", &digits[..k], &digits[k..]) } else { digits[..k].to_string() }
        } else {
            format!("0.{}{}", "0".repeat((-exp - 1) as usize), digits)
        };
        format!("{}{}", if neg { "-" } else { "" }, body)
    };
    let fix = |m: &str| -> String { if m.contains('.') { let t = m.trim_end_matches('0'); if t.ends_with('.') { format!("{}0", t) } else { t.to_string() } } else { format!("{}.0", m) } };
    if let Some(i) = s.find('e') {
        let (m, x) = s.split_at(i);
        let sign = if x.as_bytes()[1] == b'-' { "-" } else { "+" };
        let digits = x[1..].trim_start_matches(['+', '-']);
        return format!("{}e{}{:0>2}", fix(m), sign, digits);
    }
    fix(&s)
}

fn cell(v: ValueRef) -> V {
    match v {
        ValueRef::Null => a("#"),
        ValueRef::Integer(n) => a(&n.to_string()),
        ValueRef::Real(f) => a(&real_text(f)),
        ValueRef::Text(t) => a(&String::from_utf8_lossy(t)),
        ValueRef::Blob(b) => a(&String::from_utf8_lossy(b)),
    }
}

fn bind(st: &mut rusqlite::Statement, ps: &[V], hash_is_null: bool) -> Result<(), String> {
    for (i, v) in ps.iter().enumerate() {
        match v {
            V::Q(_) => return Err("a sequence where a value belongs".into()),
            V::S(s) if hash_is_null && &**s == "#" => st.raw_bind_parameter(i + 1, rusqlite::types::Null),
            V::N(n) => st.raw_bind_parameter(i + 1, *n),
            V::S(s) => st.raw_bind_parameter(i + 1, &***s),
        }.map_err(err)?;
    }
    Ok(())
}

// a statement's rows, each value the text SQLite gives it and NULL as #
fn query(db: &Connection, sql: &str, ps: &[V], hash_is_null: bool) -> R {
    // a statement prepared once per connection and kept, as bun:sqlite's db.query keeps it: preparing lambda's
    // deep view chains again for every read is most of a read's cost
    let mut st = db.prepare_cached(sql).map_err(err)?;
    bind(&mut st, ps, hash_is_null)?;
    let n = st.column_count();
    let mut rows = st.raw_query();
    let mut out = Vec::new();
    while let Some(r) = rows.next().map_err(err)? {
        let mut row = Vec::with_capacity(n);
        for i in 0..n { row.push(cell(r.get_ref(i).map_err(err)?)); }
        out.push(q(row));
    }
    Ok(q(out))
}

// one statement run to its end, its rows discarded
fn step(db: &Connection, sql: &str, ps: &[V], hash_is_null: bool) -> Result<(), String> {
    let mut st = db.prepare(sql).map_err(err)?;
    bind(&mut st, ps, hash_is_null)?;
    let mut rows = st.raw_query();
    while rows.next().map_err(err)?.is_some() {}
    Ok(())
}

fn changes(db: &Connection) -> Result<i64, String> { db.query_row("select total_changes()", [], |r| r.get(0)).map_err(err) }

// one write call, one transaction
fn write<T>(p: &str, work: impl FnOnce(&Connection) -> Result<T, String>) -> Result<T, String> {
    let db = open(p, false)?;
    db.execute_batch("begin").map_err(err)?;
    match work(&db) {
        Ok(o) => { db.execute_batch("commit").map_err(err)?; Ok(o) }
        Err(e) => { let _ = db.execute_batch("rollback"); Err(e) }
    }
}

thread_local! {
    // PRAGMA data_version moves when ANOTHER connection commits, so it is asked on a connection kept
    // read-only, one per path, closed before its file is removed or renamed; sqlite:query reads on it too
    static WATCHED: RefCell<HashMap<String, Rc<Connection>>> = RefCell::new(HashMap::new());
}

fn watched(p: &str) -> Result<Rc<Connection>, String> {
    if let Some(c) = WATCHED.with(|w| w.borrow().get(p).cloned()) { return Ok(c); }
    let c = Rc::new(open(p, true)?);
    c.set_prepared_statement_cache_capacity(1024);
    WATCHED.with(|w| w.borrow_mut().insert(p.to_string(), c.clone()));
    Ok(c)
}

fn unwatch(p: &str) { WATCHED.with(|w| { w.borrow_mut().remove(p); }); }

fn rm(p: &str) { let _ = std::fs::remove_file(p); }

// the store's identity: its header's file change counter (bytes 24 to 27), which every commit of a rollback-journal
// store moves, whoever commits; -1 where there is no file yet; in WAL mode, where no commit moves it, a value that
// never repeats (compile:mark_commits)
static UNIQUE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn header_open(p: &str) -> Result<Option<std::fs::File>, String> {
    use std::io::ErrorKind::NotFound;
    match std::fs::metadata(p) { Ok(m) if m.is_file() => {} Ok(_) => return Ok(None), Err(e) if e.kind() == NotFound => return Ok(None), Err(e) => return Err(err(e)) }
    match std::fs::File::open(p) { Ok(f) => Ok(Some(f)), Err(e) if e.kind() == NotFound => Ok(None), Err(e) => Err(err(e)) }
}
fn commits(p: &str) -> Result<String, String> { identity(&mut header_open(p)?) }
fn identity(f: &mut Option<std::fs::File>) -> Result<String, String> {
    use std::io::{Read, Seek, SeekFrom};
    let f = match f { Some(f) => f, None => return Ok("-1".into()) };
    f.seek(SeekFrom::Start(0)).map_err(err)?;
    let mut h = [0u8; 100];
    let mut n = 0;
    while n < 100 {
        match f.read(&mut h[n..]) { Ok(0) => break, Ok(k) => n += k, Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {} Err(e) => return Err(err(e)) }
    }
    if n < 100 { return Ok("-1".into()); }
    if h[18] == 2 || h[19] == 2 {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(err)?.as_nanos();
        return Ok(format!("wal:{}:{}", t, UNIQUE.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1));
    }
    Ok(u32::from_be_bytes([h[24], h[25], h[26], h[27]]).to_string())
}

fn run(x: &V) -> R {
    let p = text(&at(x, 0)?)?;
    let sql = text(&at(x, 1)?)?;
    let rows = seq(&at(x, 2)?)?;
    write(&p, |db| {
        let mut st = db.prepare(&sql).map_err(err)?;
        let mut n = 0i64;
        for r in rows.iter() {
            let res = (|| -> Result<(), String> {
                st.clear_bindings();
                bind(&mut st, &seq(r)?, true)?;
                let mut rs = st.raw_query();
                while rs.next().map_err(err)?.is_some() {}
                Ok(())
            })();
            if let Err(e) = res { return Err(format!("{} -- row {} of {}", e, n + 1, rows.len())); }
            n += 1;
        }
        Ok(V::N(n))
    })
}

thread_local! { static HELD: RefCell<Option<(String, Rc<Connection>)>> = const { RefCell::new(None) }; }

/// ask with p's writer held from before it reads until its program ends, so no other process changes in between what
/// it judges; released where it runs no program
pub fn reserve(p: &str, ask: impl FnOnce() -> R) -> R {
    let db = Rc::new(open(p, false)?);
    db.execute_batch("begin immediate").map_err(err)?;
    HELD.with(|h| *h.borrow_mut() = Some((p.to_string(), db)));
    let out = ask();
    if let Some((_, db)) = HELD.with(|h| h.borrow_mut().take()) { db.execute_batch("rollback").map_err(err)?; }
    out
}

fn program(x: &V) -> R {
    let p = text(&at(x, 0)?)?;
    let steps = seq(&at(x, 1)?)?;
    let held = HELD.with(|h| { let mut h = h.borrow_mut(); if h.as_ref().is_some_and(|(q, _)| *q == p) { h.take() } else { None } });
    let db = match held {
        Some((_, db)) => db,
        None => { let db = Rc::new(open(&p, false)?); db.execute_batch("begin").map_err(err)?; db }
    };
    match run_steps(&db, &steps) {
        Ok(o) => {
            let committed = matches!(seq(&o)?.first(), Some(V::S(s)) if &**s == "committed");
            db.execute_batch(if committed { "commit" } else { "rollback" }).map_err(err)?;
            Ok(o)
        }
        Err(e) => { let _ = db.execute_batch("rollback"); Err(e) }
    }
}

fn run_steps(db: &Connection, steps: &[V]) -> R {
    let mut answers = Vec::new();
    let mut denied = Vec::new();
    let mut n = 0i64;
    for stp in steps {
        n += 1;
        let s = seq(stp)?;
        let kind = text(&s[0])?;
        let sql = text(&s[1])?;
        let ps: Vec<V> = if s.len() > 2 { seq(&s[2])?.to_vec() } else { vec![] };
        let guard = if s.len() > 3 && kind != "fix" { text(&s[3])? } else { String::new() };
        let res = (|| -> Result<Option<V>, String> {
            if !guard.is_empty() && seq(&query(db, &guard, &[], true)?)?.is_empty() { answers.push(q(vec![])); return Ok(None); }
            match kind.as_str() {
                // a put stores its values as they are, # among them
                "exec" | "put" => {
                    let was = changes(db)?;
                    if !ps.is_empty() { step(db, &sql, &ps, kind == "exec")?; } else { db.execute_batch(&sql).map_err(err)?; }
                    answers.push(V::N(changes(db)? - was));
                }
                "rows" => answers.push(query(db, &sql, &ps, true)?),
                "fix" => {
                    let was = changes(db)?;
                    let mut before = -1;
                    while before != changes(db)? { before = changes(db)?; step(db, &sql, &ps, true)?; }
                    answers.push(V::N(changes(db)? - was));
                }
                "refuse" => {
                    let rows = query(db, &sql, &ps, true)?;
                    if !seq(&rows)?.is_empty() { return Ok(Some(q(vec![a("refused"), V::N(n), rows]))); }
                    answers.push(rows);
                }
                "deny" => {
                    let rows = query(db, &sql, &ps, true)?;
                    if !seq(&rows)?.is_empty() { denied.push(q(vec![V::N(n), rows.clone()])); }
                    answers.push(rows);
                }
                k => return Err(format!("no step of kind {}", k)),
            }
            Ok(None)
        })();
        match res {
            Ok(Some(refused)) => return Ok(refused),
            Ok(None) => {}
            Err(e) => {
                let head: String = sql.chars().take(300).collect();
                return Err(format!("sqlite:program, step {} ({}): {} -- {}", n, kind, e, head));
            }
        }
    }
    if !denied.is_empty() { return Ok(q(vec![a("denied"), q(denied)])); }
    Ok(q(vec![a("committed"), q(answers)]))
}

fn reg(name: &str, f: impl Fn(&V) -> R + 'static) -> Result<(), String> { register(name, Rc::new(f)) }

/// Register the platform for the lambda read from lambda_path (module:root is its directory).
pub fn register_all(lambda_path: &str) -> Result<(), String> {
    let root = std::fs::canonicalize(lambda_path).ok()
        .and_then(|p| p.parent().map(|d| d.to_string_lossy().to_string()))
        .unwrap_or_else(|| ".".to_string())
        .trim_start_matches(r"\\?\").replace('\\', "/");

    reg("clock", |_| Ok(a(&clock())))?;
    reg("round", round)?;
    reg("fs:dir", |x| {
        let p = text(x)?;
        let rd = std::fs::read_dir(&p).map_err(|_| format!("fs:dir: not a directory: {}", p))?;
        Ok(q(rd.filter_map(|e| e.ok()).map(|e| a(&e.file_name().to_string_lossy())).collect()))
    })?;
    reg("fs:read", |x| std::fs::read_to_string(text(x)?).map(|s| a(&s)).map_err(err))?;
    // path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
    reg("fs:mkdir", |x| { let p = text(x)?; std::fs::create_dir_all(&p).map_err(err)?; Ok(a(&p)) })?;
    reg("fs:write", |x| {
        let p = text(&at(x, 0)?)?;
        std::fs::write(format!("{}.build", p), text(&at(x, 1)?)?).map_err(err)?;
        std::fs::rename(format!("{}.build", p), &p).map_err(err)?;
        Ok(a(&p))
    })?;
    reg("carrier:cells", |x| crate::carrier_cells(&text(x)?))?;
    let r2 = root.clone();
    reg("module:root", move |_| Ok(a(&r2)))?;
    reg("storage:engine", |_| Ok(a("sqlite")))?;
    crate::register_module_text(lambda_path)?;

    reg("crypt:digest", |x| Ok(a(&hex(&sha256(text(x)?.as_bytes())))))?;
    // text -> text: the base64 of its UTF-8 bytes
    reg("text:base64", |x| Ok(a(&b64e(text(x)?.as_bytes()))))?;
    reg("crypt:encrypt", encrypt)?;
    reg("crypt:decrypt", decrypt)?;
    let r5 = root.clone();
    reg("env:seal", move |x| env_seal(x, master_key(&r5)))?;
    let r6 = root.clone();
    reg("fetch", move |x| fetch(x, master_key(&r6)))?;
    reg("crypt:genkey", genkey)?;
    // <algorithm, key, text, signature> -> boolean: whether the signature is the text's under the public key, by RS256
    // or ES256. The key is a JSON Web Key's text and the signature is in base64url, as a signed token and its issuer
    // write them (RFC 7515, 7517, 7518). A malformed signature is none, and so is any under a key the algorithm does not
    // take.
    // ring has no build for firmware, where the name stays unresolved.
    #[cfg(not(target_os = "uefi"))]
    reg("crypt:verify", verify)?;
    let r3 = root.clone();
    reg("crypt:keyed", move |_| Ok(a(if master_key(&r3).is_some() { "T" } else { "F" })))?;
    let r4 = root.clone();
    reg("hook:seal", move |x| {
        let key = master_key(&r4).ok_or_else(|| format!("hook:seal: there is no {} to store a value through a Function with", KEY))?;
        ev(&a("hook:write"), &q(vec![a(&key), at(x, 0)?, at(x, 1)?, at(x, 2)?]))
    })?;

    reg("sqlite:exec", |x| {
        let p = text(&at(x, 0)?)?;
        let sql = text(&at(x, 1)?)?;
        write(&p, |db| db.execute_batch(&sql).map_err(err))?;
        Ok(a(&p))
    })?;
    reg("sqlite:run", run)?;
    // a failed read names its statement, as sqlite:program's error names its step's
    reg("sqlite:query", |x| {
        let s = text(&at(x, 1)?)?;
        query(&*watched(&text(&at(x, 0)?)?)?, &s, &seq(&at(x, 2)?)?, false)
            .map_err(|e| format!("sqlite:query: {} -- {}", e, s.chars().take(300).collect::<String>().replace('\n', " ")))
    })?;
    reg("sqlite:scratch", |x| {
        let db = open(":memory:", false)?;
        db.execute_batch(&text(&at(x, 0)?)?).map_err(err)?;
        query(&db, &text(&at(x, 1)?)?, &seq(&at(x, 2)?)?, false)
    })?;
    // <script ending in begin immediate, path, identity, script, sql, parameters> -> rows, or #moved: the rest run
    // only where the store's identity, read while the lock is held, is the one given (a check's put, compile:pt_run)
    // the header is read through a handle opened before the lock and dropped after the connection (declared first, so
    // dropped last): closing a file on a POSIX system releases every lock the process holds on it, SQLite's among them
    reg("sqlite:scratch_if", |x| {
        let mut h = header_open(&text(&at(x, 1)?)?)?;
        let db = open(":memory:", false)?;
        db.execute_batch(&text(&at(x, 0)?)?).map_err(err)?;
        if identity(&mut h)? != text(&at(x, 2)?)? { db.execute_batch("rollback").map_err(err)?; return Ok(a("#moved")); }
        db.execute_batch(&text(&at(x, 3)?)?).map_err(err)?;
        query(&db, &text(&at(x, 4)?)?, &seq(&at(x, 5)?)?, false)
    })?;
    reg("sqlite:commits", |x| Ok(a(&commits(&text(x)?)?)))?;
    reg("sqlite:program", program)?;
    reg("sqlite:data_version", |x| {
        let c = watched(&text(x)?)?;
        c.query_row("pragma data_version", [], |r| r.get::<_, i64>(0)).map(V::N).map_err(err)
    })?;
    reg("sqlite:fresh", |x| {
        let p = text(x)?;
        unwatch(&p);
        for f in [p.clone(), format!("{}-wal", p), format!("{}-shm", p), format!("{}-journal", p), format!("{}.commits", p)] { rm(&f); }
        Ok(a(&p))
    })?;
    reg("sqlite:install", |x| {
        let (build, p) = (text(&at(x, 0)?)?, text(&at(x, 1)?)?);
        if std::path::Path::new(&p).exists() { return Err(format!("sqlite:install refuses: {} exists; a store that exists is changed in place, never overwritten by a fresh build", p)); }
        unwatch(&build); unwatch(&p);
        std::fs::rename(&build, &p).map_err(err)?;
        Ok(a(&p))
    })?;
    reg("sqlite:copy", |x| {
        let (from, to) = (text(&at(x, 0)?)?, text(&at(x, 1)?)?);
        if from == to || !std::path::Path::new(&from).exists() { return Err(format!("sqlite:copy refuses: nothing to copy from {} to {}", from, to)); }
        unwatch(&to);
        for f in [to.clone(), format!("{}-wal", to), format!("{}-shm", to), format!("{}-journal", to)] { rm(&f); }
        let db = open(&from, true)?;
        step(&db, "vacuum into ?", &[a(&to)], false)?;
        Ok(a(&to))
    })?;
    reg("sqlite:replace", |x| {
        let (build, p) = (text(&at(x, 0)?)?, text(&at(x, 1)?)?);
        unwatch(&build); unwatch(&p); unwatch(&format!("{}.prior", p));
        if std::path::Path::new(&p).exists() {
            rm(&format!("{}.prior", p));
            std::fs::rename(&p, format!("{}.prior", p)).map_err(err)?;
        }
        std::fs::rename(&build, &p).map_err(err)?;
        Ok(a(&p))
    })?;
    let _ = show;
    Ok(())
}
