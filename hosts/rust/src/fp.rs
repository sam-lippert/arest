//! AREST's evaluator in Rust (Backus 1978, sections 11, 13 and 14). Rust has no functions of any number of arguments and
//! makes no program while it runs, so the calls of the shared file are read here as a text. An atom is a text, or a number
//! where it is a numeral; truth is the atoms "T" and "F", which have a form of their own; a sequence is shared and grows at
//! its ends; a store of cells keeps the order they came in.
use std::borrow::Cow;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::rc::Rc;

#[derive(Clone, Default)]
pub enum Obj {
    Num(i64),
    Truth(bool),
    Text(Rc<str>),
    Seq(Seq),
    Cells(Store),
    /// What a definition ends in is to be applied yet.
    #[default]
    Last,
}
use Obj::*;

pub fn text(s: &str) -> Obj {
    match s {
        "T" => Truth(true),
        "F" => Truth(false),
        _ => Text(s.into()),
    }
}

/* ---- the calls of the shared file ---- */

struct Reader<'a>(&'a [u8], usize);
impl Reader<'_> {
    fn next(&mut self) -> u8 {
        self.1 += 1;
        self.0[self.1 - 1]
    }
    fn string(&mut self) -> String {
        self.1 += 1;
        let mut b = vec![];
        loop {
            match self.next() {
                b'"' => return String::from_utf8(b).expect("a text"),
                b'\\' => b.push(match self.next() {
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    c => c,
                }),
                c => b.push(c),
            }
        }
    }
    fn object(&mut self) -> Obj {
        let f = self.next();
        if f == b'P' {
            self.1 += 4;
            return phi();
        }
        self.1 += 1;
        let x = match f {
            b'A' => text(&self.string()),
            b'N' => {
                let mut n = 0;
                while self.0[self.1].is_ascii_digit() {
                    n = n * 10 + (self.next() - b'0') as i64;
                }
                Num(n)
            }
            b'K' => seq(vec![text("CONST"), self.object()]),
            _ => {
                let mut v = vec![];
                while self.0[self.1] != b')' {
                    v.push(self.object());
                    self.1 += (self.0[self.1] == b',') as usize;
                }
                seq(v)
            }
        };
        self.1 += 1;
        x
    }
}
/// The object that a text of the shared language says.
pub fn object(text: &str) -> Obj {
    Reader(text.as_bytes(), 0).object()
}

/* ---- sequences ---- */

/// n members of a shared vector from o on, or h before t.
#[derive(Clone)]
pub enum Seq {
    Part { b: Rc<RefCell<Vec<Obj>>>, o: u32, n: u32 },
    Few(Rc<[Obj]>),
    Link(Rc<(Obj, Seq)>, u32),
}
impl Seq {
    pub fn len(&self) -> usize {
        match self {
            Seq::Part { n, .. } | Seq::Link(_, n) => *n as usize,
            Seq::Few(a) => a.len(),
        }
    }
    pub fn get(&self, mut i: usize) -> Option<Obj> {
        let mut s = self;
        loop {
            match s {
                Seq::Part { b, o, n } => return if i < *n as usize { Some(b.borrow()[*o as usize + i].clone()) } else { None },
                Seq::Few(a) => return a.get(i).cloned(),
                Seq::Link(l, _) if i == 0 => return Some(l.0.clone()),
                Seq::Link(l, _) => {
                    s = &l.1;
                    i -= 1;
                }
            }
        }
    }
    fn each(&self, mut f: impl FnMut(&Obj)) {
        let mut s = self;
        loop {
            match s {
                Seq::Part { b, o, n } => return b.borrow()[*o as usize..(o + n) as usize].iter().for_each(f),
                Seq::Few(a) => return a.iter().for_each(f),
                Seq::Link(l, _) => {
                    f(&l.0);
                    s = &l.1;
                }
            }
        }
    }
    fn to_vec(&self) -> Vec<Obj> {
        let mut v = Vec::with_capacity(self.len());
        self.each(|x| v.push(x.clone()));
        v
    }
}
pub fn seq(v: Vec<Obj>) -> Obj {
    if v.len() <= 8 {
        Seq(Seq::Few(v.into()))
    } else {
        let n = v.len() as u32;
        Seq(Seq::Part { b: Rc::new(RefCell::new(v)), o: 0, n })
    }
}
pub fn phi() -> Obj {
    seq(vec![])
}
impl Obj {
    fn is_seq(&self) -> bool {
        matches!(self, Seq(_) | Cells(_))
    }
    pub fn seq(&self) -> Cow<'_, Seq> {
        match self {
            Seq(s) => Cow::Borrowed(s),
            Cells(c) => {
                let cells = c.with(|m| m.cells.iter().filter_map(|(k, x)| Some(seq(vec![text("CELL"), k.clone(), x.clone()?]))).collect());
                let Seq(s) = seq(cells) else { unreachable!() };
                Cow::Owned(s)
            }
            _ => panic!("not a sequence: {}", self.str()),
        }
    }
    pub fn items(&self) -> Vec<Obj> {
        self.seq().to_vec()
    }
    pub fn part(&self, i: usize) -> Obj {
        self.seq().get(i).unwrap_or_else(phi)
    }
    fn is_null(&self) -> bool {
        self.is_seq() && self.seq().len() == 0
    }
    pub fn num(&self) -> i64 {
        match self {
            Num(n) => *n,
            _ => self.str().parse().unwrap_or_else(|_| panic!("not a number: {}", self.str())),
        }
    }
    pub fn str(&self) -> Cow<'_, str> {
        Cow::Borrowed(match self {
            Num(n) => return Cow::Owned(n.to_string()),
            Text(s) => s,
            Truth(true) => "T",
            Truth(false) => "F",
            _ => panic!("a sequence is no text"),
        })
    }
}
impl PartialEq for Obj {
    fn eq(&self, y: &Obj) -> bool {
        match (self, y) {
            (Num(a), Num(b)) => a == b,
            (Truth(a), Truth(b)) => a == b,
            (Text(a), Text(b)) => a == b,
            _ if self.is_seq() && y.is_seq() => self.seq().len() == y.seq().len() && self.items() == y.items(),
            _ => !self.is_seq() && !y.is_seq() && self.str() == y.str(),
        }
    }
}
fn tl(x: &Obj) -> Obj {
    Seq(match &*x.seq() {
        Seq::Link(l, _) => l.1.clone(),
        Seq::Few(a) => Seq::Few(a[1..].into()),
        Seq::Part { b, o, n } => Seq::Part { b: b.clone(), o: o + 1, n: n - 1 },
    })
}
fn before(y: Obj, x: &Seq) -> Obj {
    Seq(Seq::Link(Rc::new((y, x.clone())), x.len() as u32 + 1))
}
fn apndl(y: &Obj, x: &Obj) -> Obj {
    let s = x.seq();
    if s.len() >= 8 {
        return before(y.clone(), &s);
    }
    let mut v = Vec::with_capacity(s.len() + 1);
    v.push(y.clone());
    s.each(|x| v.push(x.clone()));
    seq(v)
}
/// Puts members after a sequence: in its vector, where that ends with it.
fn after(x: &Obj, more: impl FnOnce(&mut Vec<Obj>)) -> Obj {
    let x = x.seq();
    if let Seq::Part { b, o, n } = &*x {
        let mut v = b.borrow_mut();
        if v.len() == (o + n) as usize {
            more(&mut v);
            return Seq(Seq::Part { b: b.clone(), o: *o, n: v.len() as u32 - o });
        }
    }
    let mut v = x.to_vec();
    more(&mut v);
    seq(v)
}
fn cat(x: &Obj, y: &Obj) -> Obj {
    if x.is_null() {
        return y.clone();
    }
    let more = y.items();
    if more.is_empty() { x.clone() } else { after(x, |v| v.extend(more)) }
}
fn extract(x: &Obj, i: usize, j: usize) -> Obj {
    let s = x.seq();
    let j = j.min(s.len());
    if i >= j {
        return phi();
    }
    match &*s {
        Seq::Part { b, o, .. } => Seq(Seq::Part { b: b.clone(), o: o + i as u32, n: (j - i) as u32 }),
        Seq::Few(a) => Seq(Seq::Few(a[i..j].into())),
        _ => seq(s.to_vec()[i..j].to_vec()),
    }
}
fn set(x: &Obj, i: usize, y: &Obj) -> Obj {
    let mut v = x.items();
    if i < v.len() {
        v[i] = y.clone();
    }
    seq(v)
}

/* ---- stores of cells: the newest has the map, and each before it says how it differs, so a change costs the same however
   many cells there are ---- */

/// A quick way from a name to its place (FNV).
struct Names(u64);
impl Default for Names {
    fn default() -> Names {
        Names(0xcbf29ce484222325)
    }
}
impl Hasher for Names {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = (self.0 ^ *b as u64).wrapping_mul(0x100000001b3);
        }
    }
    fn write_i64(&mut self, n: i64) {
        self.0 = (self.0 ^ n as u64).wrapping_mul(0x9e3779b97f4a7c15);
    }
}
type By<K, V> = HashMap<K, V, BuildHasherDefault<Names>>;
/// The cells in the order they came in. One that is taken away leaves its place empty.
#[derive(Default)]
struct Map {
    places: By<Obj, usize>,
    cells: Vec<(Obj, Option<Obj>)>,
}
impl Map {
    fn get(&self, k: &Obj) -> Option<Obj> {
        self.places.get(k).and_then(|i| self.cells[*i].1.clone())
    }
    fn put(&mut self, k: Obj, x: Option<Obj>) -> Option<Obj> {
        if let Some(&i) = self.places.get(&k) {
            if x.is_none() {
                self.places.remove(&k);
                if i + 1 == self.cells.len() {
                    return self.cells.pop().unwrap().1;
                }
            }
            return std::mem::replace(&mut self.cells[i].1, x);
        }
        if x.is_some() {
            self.places.insert(k.clone(), self.cells.len());
            self.cells.push((k, x));
        }
        None
    }
}
enum State {
    Now(Map),
    Before(Obj, Option<Obj>, Store),
}
#[derive(Clone)]
pub struct Store(Rc<RefCell<State>>);
impl Store {
    fn new(m: Map) -> Store {
        Store(Rc::new(RefCell::new(State::Now(m))))
    }
    fn root(&self) {
        let mut chain = vec![];
        let mut s = self.clone();
        loop {
            let next = match &*s.0.borrow() {
                State::Now(_) => break,
                State::Before(_, _, n) => n.clone(),
            };
            chain.push(std::mem::replace(&mut s, next));
        }
        while let Some(p) = chain.pop() {
            let State::Before(k, x, _) = p.0.replace(State::Now(Map::default())) else { unreachable!() };
            let State::Now(mut m) = s.0.replace(State::Now(Map::default())) else { unreachable!() };
            let now = m.put(k.clone(), x);
            s.0.replace(State::Before(k, now, p.clone()));
            p.0.replace(State::Now(m));
            s = p;
        }
    }
    fn with<R>(&self, f: impl FnOnce(&Map) -> R) -> R {
        if !matches!(&*self.0.borrow(), State::Now(_)) {
            self.root();
        }
        match &*self.0.borrow() {
            State::Now(m) => f(m),
            _ => unreachable!(),
        }
    }
}
impl Eq for Obj {}
impl Hash for Obj {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Num(n) => n.hash(h),
            _ => self.str().hash(h),
        }
    }
}
/// The name of a cell. A numeral is a number, so that it is found by either.
fn key(k: &Obj) -> Obj {
    match k {
        Text(s) if s.len() < 16 && s.bytes().all(|b| b.is_ascii_digit()) && (s.len() == 1 || !s.starts_with('0')) => s.parse().map_or(k.clone(), Num),
        _ => k.clone(),
    }
}
fn cells(s: &Obj) -> Store {
    if let Cells(c) = s {
        return c.clone();
    }
    let mut m = Map::default();
    s.seq().each(|c| {
        if !m.places.contains_key(&key(&c.part(1))) {
            m.put(key(&c.part(1)), Some(c.part(2)));
        }
    });
    Store::new(m)
}
fn store(s: &Obj, k: &Obj, x: &Obj) -> Obj {
    let (c, k) = (cells(s), key(k));
    c.with(|_| ());
    let State::Now(mut m) = c.0.replace(State::Now(Map::default())) else { unreachable!() };
    let was = m.put(k.clone(), Some(x.clone()));
    let r = Store::new(m);
    c.0.replace(State::Before(k, was, r.clone()));
    Cells(r)
}

/* ---- texts: their characters are those of Unicode ---- */

fn char(c: &Obj) -> char {
    char::from_u32(c.num() as u32).unwrap_or('\u{fffd}')
}
fn sub(x: &Obj, i: usize, j: usize) -> Obj {
    let s = x.str();
    if s.is_ascii() {
        let j = j.min(s.len());
        return text(if i < j { &s[i..j] } else { "" });
    }
    text(&s.chars().skip(i).take(j.saturating_sub(i)).collect::<String>())
}
fn implode(sep: &str, x: &Obj) -> Obj {
    let (mut s, mut first) = (String::new(), true);
    x.seq().each(|y| {
        if !first {
            s.push_str(sep);
        }
        first = false;
        s.push_str(&y.str());
    });
    text(&s)
}

/* ---- the primitives: what is given, and the functions of its own that this host has for definitions of the file ---- */

pub type F = Rc<dyn Fn(&Obj) -> Obj>;
fn one(f: impl Fn(&Obj) -> Obj + 'static) -> F {
    Rc::new(f)
}
fn two(f: impl Fn(&Obj, &Obj) -> Obj + 'static) -> F {
    Rc::new(move |x| f(&x.part(0), &x.part(1)))
}
fn three(f: impl Fn(&Obj, &Obj, &Obj) -> Obj + 'static) -> F {
    Rc::new(move |x| f(&x.part(0), &x.part(1), &x.part(2)))
}
fn place(x: &Obj) -> usize {
    x.num() as usize
}
fn numbers(f: impl Fn(i64, i64) -> i64 + 'static) -> F {
    two(move |x, y| Num(f(x.num(), y.num())))
}
fn primitive(m: &'static Machine, name: &str) -> Option<F> {
    Some(match name {
        "id" => one(|x| x.clone()),
        "tl" => one(tl),
        "null" => one(|x| Truth(x.is_null())),
        "atom" => one(|x| Truth(!x.is_seq() || x.is_null())),
        "apndl" => two(apndl),
        "eq" => two(|x, y| Truth(x == y)),
        "apply" => two(|f, x| m.apply(f, x)),
        "chars" => one(|x| seq(x.str().chars().map(|c| text(&c.to_string())).collect())),
        "text" => one(|x| implode("", x)),
        "code" => one(|c| Num(c.str().chars().next().map_or(0, |c| c as i64))),
        "char" => one(|n| text(&char(n).to_string())),

        "length" => one(|x| Num(x.seq().len() as i64)),
        "not" => one(|x| Truth(!matches!(x, Truth(true)))),
        "reverse" => one(|x| seq(x.items().into_iter().rev().collect())),
        "apndr" => two(|x, y| after(x, |v| v.push(y.clone()))),
        "cat" => two(cat),
        "at" => three(|none, x, i| x.seq().get(place(i)).unwrap_or_else(|| none.clone())),
        "extract" => three(|x, i, j| extract(x, place(i), place(j))),
        "set" => three(|x, i, y| set(x, place(i), y)),
        "+" => numbers(|a, b| a + b),
        "*" => numbers(|a, b| a * b),
        "monus" => numbers(|a, b| (a - b).max(0)),
        "/" => numbers(|a, b| if b == 0 { 0 } else { a / b }),
        "mod" => numbers(|a, b| if b == 0 { a } else { a % b }),
        "lt" => two(|x, y| Truth(x.num() < y.num())),
        "size" => one(|x| Num(x.str().chars().count() as i64)),
        "codes" => one(|x| seq(x.str().chars().map(|c| Num(c as i64)).collect())),
        "ofcodes" => one(|x| text(&x.items().iter().map(char).collect::<String>())),
        "implode" => two(|sep, x| implode(&sep.str(), x)),
        "sub" => three(|x, i, j| sub(x, place(i), place(j))),
        "split" => two(|x, sep| seq(x.str().split(&*sep.str()).map(text).collect())),
        "less" => two(|x, y| Truth(x.str() < y.str())),
        "fetch" => three(|none, s, k| cells(s).with(|m| m.get(&key(k))).unwrap_or_else(|| none.clone())),
        "has" => two(|s, k| Truth(cells(s).with(|m| m.places.contains_key(&key(k))))),
        "store" => three(store),
        "values" => one(|s| seq(cells(s).with(|m| m.cells.iter().filter_map(|c| c.1.clone()).collect()))),
        _ => return m.registered.borrow().get(name).cloned(),
    })
}

/* ---- the forms, as functions of functions ---- */

#[derive(Default)]
pub struct Machine {
    defs: RefCell<By<String, Obj>>,
    registered: RefCell<By<String, F>>,
    /// Each definition, made when it is first applied: as it is applied, and as what another ends in.
    functions: RefCell<By<String, (F, F)>>,
    /// What a definition ends in is applied after it and not within it, so a loop of definitions needs no stack.
    next: Cell<Option<(F, Obj)>>,
}
impl Machine {
    pub fn register(&self, name: &str, f: impl Fn(&Obj) -> Obj + 'static) {
        self.registered.borrow_mut().insert(name.into(), Rc::new(f));
    }
    pub fn load(&self, file: &str) {
        for line in file.lines() {
            let mut r = Reader(line.as_bytes(), 4);
            let name = r.string();
            r.1 += 1;
            self.defs.borrow_mut().insert(name, r.object());
        }
    }
    fn named(&'static self, name: &str, last: bool) -> F {
        if let Some(f) = self.functions.borrow().get(name) {
            return if last { f.1.clone() } else { f.0.clone() };
        }
        let mut functions = self.functions.borrow_mut();
        let f = functions.entry(name.into()).or_insert_with(|| {
            let defs = self.defs.borrow();
            let body = defs.get(name).or_else(|| defs.get(&format!("= {name}"))).unwrap_or_else(|| panic!("nothing is defined as {name}")).clone();
            let f = OnceCell::new();
            let start: F = Rc::new(move |x| f.get_or_init(|| self.rho(&body, true))(x));
            let end = start.clone();
            let whole = move |x: &Obj| {
                let mut r = start(x);
                while let Last = r {
                    let (f, x) = self.next.take().expect("what comes next");
                    r = f(&x);
                }
                r
            };
            let end = move |x: &Obj| {
                self.next.set(Some((end.clone(), x.clone())));
                Last
            };
            (Rc::new(whole), Rc::new(end))
        });
        if last { f.1.clone() } else { f.0.clone() }
    }
    /// The function that an object stands for (13.3.2), and with `last` one that may leave what it ends in to be applied.
    fn rho(&'static self, o: &Obj, last: bool) -> F {
        if let Num(n) = o {
            let i = *n as usize - 1;
            return Rc::new(move |x| match x {
                Seq(s) => s.get(i),
                _ => x.seq().get(i),
            }.unwrap_or_else(phi));
        }
        if !o.is_seq() {
            return primitive(self, &o.str()).unwrap_or_else(|| self.named(&o.str(), last));
        }
        let v = o.items();
        let all = |v: &[Obj]| v.iter().map(|f| self.rho(f, false)).collect::<Vec<F>>();
        let form = if v[0].is_seq() { "".into() } else { v[0].str() };
        match &*form {
            "CONST" => {
                let k = v[1].clone();
                Rc::new(move |_| k.clone())
            }
            "COMP" if v.len() == 1 => one(|x| x.clone()),
            "COMP" => {
                let (f, gs) = (self.rho(&v[1], last), all(&v[2..]));
                Rc::new(move |x| match gs.split_last() {
                    None => f(x),
                    Some((g, gs)) => f(&gs.iter().rev().fold(g(x), |x, g| g(&x))),
                })
            }
            "CONS" => {
                let fs = all(&v[1..]);
                Rc::new(move |x| if fs.len() <= 8 { Seq(Seq::Few(fs.iter().map(|f| f(x)).collect())) } else { seq(fs.iter().map(|f| f(x)).collect()) })
            }
            "COND" => {
                let (p, f, g) = (self.rho(&v[1], false), self.rho(&v[2], last), self.rho(&v[3], last));
                Rc::new(move |x| if let Truth(true) = p(x) { f(x) } else { g(x) })
            }
            // these two are defined in the file, as `= let` and `= pap`
            "let" => {
                let (e, f) = (self.rho(&v[1], false), self.rho(&v[2], last));
                Rc::new(move |x| f(&before(e(x), &x.seq())))
            }
            "pap" => {
                let (f, v) = (self.rho(&v[1], false), seq(v[2..].to_vec()));
                Rc::new(move |x| f(&cat(&v, x)))
            }
            _ => {
                let (f, o) = (self.rho(&v[0], last), o.clone());
                Rc::new(move |x| f(&seq(vec![o.clone(), x.clone()])))
            }
        }
    }
    pub fn apply(&'static self, f: &Obj, x: &Obj) -> Obj {
        self.rho(f, false)(x)
    }
}
