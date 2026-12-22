// JSON as the core's objects, and back: an array, or an object's members in order, is a sequence, an object's member
// being <key, value>; a string is an atom; a number is its numeral as text, as the store holds every value; true and
// false are T and F; null is the empty sequence. An answer is written as JSON, a sequence as an array, a text as a
// string and the core's own number as a number.
use crate::{a, q, R, V};

struct Rd<'t> { t: &'t str, i: usize }

impl Rd<'_> {
    fn bad<T>(&self) -> Result<T, String> {
        Err(format!("JSON at {}: {}", self.i, self.t[self.i..].chars().take(40).collect::<String>()))
    }
    fn next(&self) -> Option<u8> { self.t.as_bytes().get(self.i).copied() }
    fn space(&mut self) { while matches!(self.next(), Some(b' ' | b'\t' | b'\r' | b'\n')) { self.i += 1; } }
    fn unit(&mut self) -> Result<u32, String> {
        let u = self.t.get(self.i..self.i + 4).filter(|h| h.bytes().all(|b| b.is_ascii_hexdigit()))
            .and_then(|h| u32::from_str_radix(h, 16).ok());
        match u { Some(u) => { self.i += 4; Ok(u) } None => self.bad() }
    }
    fn string(&mut self) -> Result<String, String> {
        if self.next() != Some(b'"') { return self.bad(); }
        self.i += 1;
        let mut o = String::new();
        loop {
            let from = self.i;
            while !matches!(self.next(), None | Some(b'"' | b'\\' | 0..=31)) { self.i += 1; }
            o.push_str(&self.t[from..self.i]);
            match self.next() {
                Some(b'"') => { self.i += 1; return Ok(o); }
                Some(b'\\') => {
                    let e = self.t.as_bytes().get(self.i + 1).copied();
                    if e.is_none() || !e.unwrap().is_ascii() { return self.bad(); }
                    self.i += 2;
                    o.push(match e.unwrap() {
                        b'n' => '\n', b'r' => '\r', b't' => '\t', b'b' => '\u{8}', b'f' => '\u{c}',
                        c @ (b'"' | b'\\' | b'/') => c as char,
                        b'u' => {
                            let hi = self.unit()?;
                            let mut cp = hi;
                            if (0xD800..0xDC00).contains(&hi) && self.t[self.i..].starts_with("\\u") {
                                let back = self.i;
                                self.i += 2;
                                let lo = self.unit()?;
                                if (0xDC00..0xE000).contains(&lo) { cp = 0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00); } else { self.i = back; }
                            }
                            char::from_u32(cp).unwrap_or('\u{fffd}')
                        }
                        _ => return self.bad(),
                    });
                }
                _ => return self.bad(),
            }
        }
    }
    fn list(&mut self, close: u8, item: &mut dyn FnMut(&mut Self) -> R) -> R {
        self.i += 1;
        self.space();
        let mut o = Vec::new();
        if self.next() == Some(close) { self.i += 1; return Ok(q(o)); }
        loop {
            o.push(item(self)?);
            self.space();
            match self.next() {
                Some(c) if c == close => { self.i += 1; return Ok(q(o)); }
                Some(b',') => { self.i += 1; self.space(); }
                _ => return self.bad(),
            }
        }
    }
    fn value(&mut self) -> R {
        self.space();
        match self.next() {
            Some(b'[') => self.list(b']', &mut |r| r.value()),
            Some(b'{') => self.list(b'}', &mut |r| {
                let k = r.string()?;
                r.space();
                if r.next() != Some(b':') { return r.bad(); }
                r.i += 1;
                Ok(q(vec![a(&k), r.value()?]))
            }),
            Some(b'"') => Ok(a(&self.string()?)),
            _ => {
                for (w, v) in [("true", a("T")), ("false", a("F")), ("null", q(vec![]))] {
                    if self.t[self.i..].starts_with(w) { self.i += w.len(); return Ok(v); }
                }
                let from = self.i;
                while matches!(self.next(), Some(b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E')) { self.i += 1; }
                match numeral(&self.t[from..self.i]) { Some(n) => Ok(a(&n)), None => { self.i = from; self.bad() } }
            }
        }
    }
}

/// A numeral without exponent or trailing zeros after the point: 1.50 is 1.5 and 1e3 is 1000.
pub fn numeral(t: &str) -> Option<String> {
    let (minus, t) = match t.strip_prefix('-') { Some(r) => (true, r), None => (false, t) };
    let (t, exp) = match t.find(['e', 'E']) { Some(e) => (&t[..e], t[e + 1..].parse::<i64>().ok()?), None => (t, 0) };
    let (whole, part) = match t.split_once('.') { Some((w, p)) if !p.is_empty() => (w, p), Some(_) => return None, None => (t, "") };
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    if whole.is_empty() || !digits(whole) || !digits(part) || (whole.len() > 1 && whole.starts_with('0')) || exp.abs() > 10000 { return None; }
    let mut all = format!("{}{}", whole, part);
    let mut point = whole.len() as i64 + exp;
    if point <= 0 { all = "0".repeat((1 - point) as usize) + &all; point = 1; }
    let point = point as usize;
    if point > all.len() { let more = point - all.len(); all.push_str(&"0".repeat(more)); }
    let front = all[..point].trim_start_matches('0');
    let back = all[point..].trim_end_matches('0');
    let front = if front.is_empty() { "0" } else { front };
    let n = if back.is_empty() { front.to_string() } else { format!("{}.{}", front, back) };
    Some(if minus && n != "0" { format!("-{}", n) } else { n })
}

pub fn parse(t: &str) -> R {
    let mut r = Rd { t, i: 0 };
    let v = r.value()?;
    r.space();
    if r.i < t.len() { return r.bad(); }
    Ok(v)
}

/// A text as JSON writes it.
pub fn text(s: &str, o: &mut String) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"), '\r' => o.push_str("\\r"), '\t' => o.push_str("\\t"),
            c if (c as u32) < 32 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
}

pub fn write(x: &V, o: &mut String) {
    match x {
        V::S(s) => text(s, o),
        V::N(n) => o.push_str(&n.to_string()),
        V::Q(v) => {
            o.push('[');
            for (i, e) in v.iter().enumerate() { if i > 0 { o.push(','); } write(e, o); }
            o.push(']');
        }
    }
}

/// An object's member of that name, where the object is read as its members in order.
pub fn member(o: &V, name: &str) -> Option<V> {
    let V::Q(ms) = o else { return None };
    ms.iter().find_map(|m| match m {
        V::Q(p) if p.len() == 2 && matches!(&p[0], V::S(k) if &**k == name) => Some(p[1].clone()),
        _ => None,
    })
}
