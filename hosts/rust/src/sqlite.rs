//! The database: SQLite's own library, called as it is.
use crate::object::{text, Obj};
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::ptr::null_mut;

type P = *mut c_void;
#[cfg_attr(windows, link(name = "winsqlite3", kind = "raw-dylib"))]
#[cfg_attr(not(windows), link(name = "sqlite3"))]
extern "C" {
    fn sqlite3_open_v2(path: *const c_char, db: *mut P, flags: c_int, vfs: *const c_char) -> c_int;
    fn sqlite3_close_v2(db: P) -> c_int;
    fn sqlite3_busy_timeout(db: P, ms: c_int) -> c_int;
    fn sqlite3_prepare_v2(db: P, sql: *const c_char, n: c_int, st: *mut P, tail: P) -> c_int;
    fn sqlite3_step(st: P) -> c_int;
    fn sqlite3_reset(st: P) -> c_int;
    fn sqlite3_finalize(st: P) -> c_int;
    fn sqlite3_bind_parameter_count(st: P) -> c_int;
    fn sqlite3_column_count(st: P) -> c_int;
    fn sqlite3_column_type(st: P, c: c_int) -> c_int;
    fn sqlite3_column_text(st: P, c: c_int) -> *const u8;
    fn sqlite3_column_bytes(st: P, c: c_int) -> c_int;
    fn sqlite3_column_double(st: P, c: c_int) -> f64;
    fn sqlite3_errmsg(db: P) -> *const c_char;
    fn sqlite3_bind_text(st: P, i: c_int, s: *const u8, n: c_int, free: isize) -> c_int;
    fn sqlite3_bind_int64(st: P, i: c_int, v: i64) -> c_int;
    fn sqlite3_bind_double(st: P, i: c_int, v: f64) -> c_int;
    fn sqlite3_bind_null(st: P, i: c_int) -> c_int;
}

pub struct Sqlite {
    db: P,
    prepared: RefCell<HashMap<String, P>>,
}

/// A numeral that reads back as it was written is stored as the number it says, so that numbers order as numbers.
enum Value {
    Whole(i64),
    Real(f64),
    Text,
}
fn value(s: &str) -> Value {
    let d = s.strip_prefix('-').unwrap_or(s);
    if s.len() > 24 || !d.starts_with(|c: char| c.is_ascii_digit()) {
        return Value::Text;
    }
    if d.bytes().all(|c| c.is_ascii_digit()) {
        let whole = d.len() <= 18 && (!d.starts_with('0') || s == "0");
        return if whole { Value::Whole(s.parse().unwrap()) } else { Value::Text };
    }
    let point = d.bytes().filter(|c| *c == b'.').count() == 1 && !d.ends_with('.') && d.bytes().all(|c| c == b'.' || c.is_ascii_digit());
    match s.parse::<f64>() {
        Ok(r) if point && shown(r) == s => Value::Real(r),
        _ => Value::Text,
    }
}
/// A number as C writes it with %.15g.
fn shown(r: f64) -> String {
    if r == 0.0 {
        return "0".into();
    }
    let s = format!("{r:.14e}");
    let (m, e) = s.split_once('e').unwrap();
    let e: i32 = e.parse().unwrap();
    let trim = |s: &str| if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.').to_string() } else { s.to_string() };
    if (-4..15).contains(&e) {
        return trim(&format!("{r:.*}", (14 - e) as usize));
    }
    format!("{}e{}{:02}", trim(m), if e < 0 { '-' } else { '+' }, e.abs())
}

impl Sqlite {
    pub fn open(path: &str) -> Result<Sqlite, String> {
        let mut db = null_mut();
        let path = CString::new(path).map_err(|e| e.to_string())?;
        unsafe {
            if sqlite3_open_v2(path.as_ptr(), &mut db, 6, null_mut()) != 0 {
                return Err("the store cannot be opened".into());
            }
            sqlite3_busy_timeout(db, 5000);
        }
        Ok(Sqlite { db, prepared: Default::default() })
    }
    fn forget(&self) {
        for (_, s) in self.prepared.borrow_mut().drain() {
            unsafe { sqlite3_finalize(s) };
        }
    }
    fn error(&self, sql: &str) -> String {
        format!("{} in {sql}", unsafe { CStr::from_ptr(sqlite3_errmsg(self.db)) }.to_string_lossy())
    }
    fn prepare(&self, sql: &str) -> Result<P, String> {
        if let Some(s) = self.prepared.borrow().get(sql) {
            return Ok(*s);
        }
        let mut st = null_mut();
        if unsafe { sqlite3_prepare_v2(self.db, sql.as_ptr() as _, sql.len() as c_int, &mut st, null_mut()) } != 0 {
            return Err(self.error(sql));
        }
        if self.prepared.borrow().len() > 1000 {
            self.forget();
        }
        self.prepared.borrow_mut().insert(sql.into(), st);
        Ok(st)
    }
    /// The rows a statement answers, every value a text; a NULL is the text of the one character 0.
    pub fn rows(&self, sql: &str, args: &[Obj]) -> Result<Vec<Vec<Obj>>, String> {
        let st = self.prepare(sql)?;
        unsafe {
            for (i, x) in args.iter().take(sqlite3_bind_parameter_count(st) as usize).enumerate() {
                let (i, s) = (i as c_int + 1, x.str());
                match value(s) {
                    _ if s == "\0" => sqlite3_bind_null(st, i),
                    Value::Whole(n) => sqlite3_bind_int64(st, i, n),
                    Value::Real(r) => sqlite3_bind_double(st, i, r),
                    Value::Text => sqlite3_bind_text(st, i, s.as_ptr(), s.len() as c_int, -1),
                };
            }
            let mut out = vec![];
            let mut rc = sqlite3_step(st);
            while rc == 100 {
                let cell = |c| match sqlite3_column_type(st, c) {
                    5 => text("\0"),
                    2 => text(&shown(sqlite3_column_double(st, c))),
                    _ => {
                        let p = sqlite3_column_text(st, c);
                        let n = sqlite3_column_bytes(st, c) as usize;
                        if n == 0 { text("") } else { text(&String::from_utf8_lossy(std::slice::from_raw_parts(p, n))) }
                    }
                };
                out.push((0..sqlite3_column_count(st)).map(cell).collect());
                rc = sqlite3_step(st);
            }
            let r = if rc == 101 { Ok(out) } else { Err(self.error(sql)) };
            sqlite3_reset(st);
            r
        }
    }
}
impl Drop for Sqlite {
    fn drop(&mut self) {
        self.forget();
        unsafe { sqlite3_close_v2(self.db) };
    }
}
