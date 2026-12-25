//! AREST in Rust: what a host registers beside the shared file, and the turning of requests into answers.
mod code;
mod object;
mod sqlite;
use code::Machine;
use object::{phi, seq, text, Obj};
use sqlite::Sqlite;
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::rc::Rc;

/// No answer: the state and every store stay as they were.
struct Bottom(String);
fn fail(why: String) -> Obj {
    resume_unwind(Box::new(Bottom(why)))
}

type Stores = Rc<RefCell<HashMap<(String, bool), Rc<Sqlite>>>>;
fn side(stores: &Stores, path: &str, old: bool) -> Result<Rc<Sqlite>, String> {
    if let Some(s) = stores.borrow().get(&(path.into(), old)) {
        return Ok(s.clone());
    }
    let s = Rc::new(Sqlite::open(path)?);
    stores.borrow_mut().insert((path.into(), old), s.clone());
    Ok(s)
}
/// Calls another service. The system's own program does it.
fn call(v: &[Obj]) -> Option<(i64, String)> {
    let mut c = std::process::Command::new("curl");
    c.args(["-sS", "--max-time", "30", "-w", "\n%{http_code}", "-X", v[0].str()]);
    for h in v[2].items() {
        c.args(["-H", &format!("{}: {}", h.seq().get(0).str(), h.seq().get(1).str())]);
    }
    if !v[3].str().is_empty() {
        c.args(["--data-binary", "@-"]);
    }
    let pipe = std::process::Stdio::piped;
    let mut p = c.arg(v[1].str()).stdin(pipe()).stdout(pipe()).stderr(pipe()).spawn().ok()?;
    p.stdin.take()?.write_all(v[3].str().as_bytes()).ok()?;
    let r = p.wait_with_output().ok()?;
    if !r.status.success() {
        return Some((0, String::from_utf8_lossy(&r.stderr).into()));
    }
    let out = String::from_utf8_lossy(&r.stdout).into_owned();
    let (body, code) = out.rsplit_once('\n')?;
    Some((code.parse().ok()?, body.into()))
}

fn machine(stores: &Stores) -> Machine {
    let mut m = Machine::default();
    let s = stores.clone();
    m.register("sql", 4, Box::new(move |v| match side(&s, v[0].str(), v[1].is()).and_then(|d| d.rows(v[2].str(), &v[3].items())) {
        Ok(rows) => seq(rows.into_iter().map(seq).collect()),
        Err(e) => fail(e),
    }));
    let s = stores.clone();
    m.register("close", 2, Box::new(move |v| {
        for old in [false, true] {
            s.borrow_mut().remove(&(v[0].str().into(), old));
        }
        if v[1].is() {
            for end in ["", "-wal", "-shm"] {
                let _ = std::fs::remove_file(format!("{}{end}", v[0].str()));
            }
        }
        phi()
    }));
    m.register("fail", 1, Box::new(|v| fail(v[0].str().into())));
    m.register("clock", 0, Box::new(|_| Obj::Num(std::time::UNIX_EPOCH.elapsed().map_or(0, |d| d.as_micros() as i64))));
    m.register("file", 1, Box::new(|v| seq(std::fs::read_to_string(v[0].str()).iter().map(|s| text(s)).collect())));
    m.register("folder", 1, Box::new(|v| match std::fs::read_dir(v[0].str()) {
        Err(_) => phi(),
        Ok(es) => seq(vec![seq(es.flatten().map(|e| seq(vec![text(&e.file_name().to_string_lossy()), Obj::Truth(e.path().is_dir())])).collect())]),
    }));
    m.register("object", 1, Box::new(|v| Machine::object(v[0].str())));
    m.register("setting", 1, Box::new(|v| text(&std::env::var(v[0].str()).unwrap_or_default())));
    m.register("call", 4, Box::new(|v| {
        let (code, body) = call(v).unwrap_or((0, "no answer".into()));
        seq(vec![Obj::Num(code), text(&body)])
    }));
    m.load(include_str!("../../../lambda/arest"));
    m
}

struct System {
    m: Machine,
    stores: Stores,
    state: Obj,
}
impl System {
    /// The transition: a request gives an answer, and the state goes on.
    fn ask(&mut self, x: Vec<Obj>) -> Vec<Obj> {
        let r = catch_unwind(AssertUnwindSafe(|| self.m.apply(&text("system"), &seq(vec![seq(x), self.state.clone()]))));
        match r {
            Ok(r) => {
                self.state = r.seq().get(1);
                r.seq().get(0).items()
            }
            Err(e) => match e.downcast::<Bottom>() {
                Ok(why) => {
                    for s in self.stores.borrow().values() {
                        let _ = s.rows("ROLLBACK", &[]); // where a step had begun
                    }
                    vec![text(&why.0), Obj::Num(1), text("")]
                }
                Err(e) => resume_unwind(e),
            },
        }
    }
}

fn run() -> i32 {
    let stores = Stores::default();
    let m = machine(&stores);
    let state = m.apply(&text("start"), &phi());
    let mut s = System { m, stores, state };
    let out = std::io::stdout();
    let say = |x: &Obj| {
        if !x.str().is_empty() {
            let _ = writeln!(out.lock(), "{}", x.str());
        }
    };
    let r = s.ask(std::env::args().skip(1).map(|a| text(&a)).collect());
    say(&r[0]);
    if r[2].str() == "lines" {
        for l in std::io::stdin().lock().lines().map_while(Result::ok) {
            say(&s.ask(vec![text("line"), text(&l)])[0]);
        }
    }
    r[1].num() as i32
}

fn main() {
    // definitions call one another as deep as sentences nest
    let t = std::thread::Builder::new().stack_size(1 << 29).spawn(run).expect("a thread");
    std::process::exit(t.join().unwrap_or(1));
}
